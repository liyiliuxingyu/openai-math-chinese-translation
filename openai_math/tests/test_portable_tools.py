"""Standard-library tests; use temporary fixtures, never edit translated papers."""
from pathlib import Path
import json
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import verify_project as verify
import resume


class SnapshotTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        paper = self.root / 'math_translation/translated/0001'
        paper.mkdir(parents=True)
        (paper / 'main.tex').write_text('\\documentclass{ctexart}\n\\input{section}\n\\bibliography{refs}\n\\includegraphics{plot}\n', encoding='utf-8')
        (paper / 'section.tex').write_text('正文 $x=1$.\n', encoding='utf-8')
        (paper / 'refs.bib').write_text('@book{x,title={Book}}\n', encoding='utf-8')
        (paper / 'plot.pdf').write_bytes(b'%PDF-fixture-image')
        (self.root / 'math_translation/original/0001').mkdir(parents=True)
        (self.root / 'output').mkdir()
        (self.root / 'output/paper.pdf').write_bytes(b'%PDF-fixture-paper')
        (self.root / 'output/combined.pdf').write_bytes(b'%PDF-fixture-combined')
        (self.root / 'math_translation/progress.json').write_text('{}')
        self.state = {'schema_version': 1, 'source_commit': 'a' * 40,
                      'catalog_total': 2, 'completed_count': 1, 'remaining_count': 1,
                      'next_index': 2, 'next_title': 'Next', 'records': [{
                          'index': 1, 'translation_dir': 'math_translation/translated/0001',
                          'entrypoint': 'math_translation/translated/0001/main.tex',
                          'source_dir': 'math_translation/original/0001',
                          'pdf': 'output/paper.pdf', 'translated_pages': 1}],
                      'progress': {'path': 'math_translation/progress.json'},
                      'combined': {'pdf': 'output/combined.pdf', 'pages': 1}}
        self.save_state()

    def save_state(self):
        (self.root / 'handoff_state.json').write_text(json.dumps(self.state), encoding='utf-8')

    def manifest(self):
        return verify.create_manifest(self.root, 'project_manifest.json')

    def check(self):
        return verify.verify_project(self.root, 'project_manifest.json', 'handoff_state.json')

    def test_complete_snapshot_and_runtime_exclusion(self):
        self.manifest()
        (self.root / 'runtime').mkdir()
        (self.root / 'runtime/new.log').write_text('generated')
        result = self.check()
        self.assertEqual(result['result'], 'pass')
        self.assertEqual(result['tex_resource_check']['resolved_reference_count'], 3)
        self.assertIn({'command': 'documentclass', 'name': 'ctexart.cls'}, result['tex_resource_check']['external_tex_resources'])

    def test_tamper_missing_and_unlisted_files_detected(self):
        self.manifest()
        (self.root / 'output/paper.pdf').write_bytes(b'tamper')
        (self.root / 'math_translation/translated/0001/section.tex').unlink()
        (self.root / 'extra.txt').write_text('not in snapshot')
        codes = {x['code'] for x in self.check()['errors']}
        self.assertTrue({'sha256_mismatch', 'missing_file', 'unlisted_file', 'missing_tex_resource'} <= codes)

    def test_state_arithmetic_and_missing_record_detected(self):
        self.state['next_index'] = 7
        self.state['remaining_count'] = 5
        self.state['records'][0]['entrypoint'] = 'missing.tex'
        self.save_state()
        self.manifest()
        codes = {x['code'] for x in self.check()['errors']}
        self.assertTrue({'next_index_mismatch', 'remaining_count_mismatch', 'missing_record_path'} <= codes)

    def test_canonical_progress_disagreement_detected(self):
        (self.root / 'math_translation/progress.json').write_text(json.dumps({'finished_papers': 0, 'completed_sequences': []}))
        self.manifest()
        codes = {x['code'] for x in self.check()['errors']}
        self.assertTrue({'canonical_progress_mismatch', 'canonical_completed_indices_mismatch'} <= codes)

    def test_unsafe_paths_rejected(self):
        for path in ['../escape', '/absolute', 'C:/absolute', 'a\\b']:
            with self.assertRaises(verify.ProjectError):
                verify.safe_path(self.root, path)

    def test_manifest_duplicate_and_invalid_digest_detected(self):
        self.manifest()
        path = self.root / 'project_manifest.json'
        data = json.loads(path.read_text())
        data['files'].append(dict(data['files'][0]))
        data['files'][1]['sha256'] = 'not-a-sha'
        path.write_text(json.dumps(data))
        codes = {x['code'] for x in self.check()['errors']}
        self.assertTrue({'duplicate_manifest_path', 'invalid_sha256', 'manifest_file_count_mismatch'} <= codes)

    def test_next_draft_bound_to_actual_file(self):
        self.state['next_item'] = {
            'draft_pdf': 'output/preview.pdf', 'draft_pdf_sha256': '0' * 64,
        }
        codes = lambda: {e['code'] for e in verify.check_state(self.root, self.state)['errors']}
        self.assertIn('missing_draft_pdf', codes())
        (self.root / 'output/preview.pdf').write_bytes(b'%PDF-fixture-preview')
        self.assertIn('state_embedded_sha256_mismatch', codes())

    def test_dry_run_protects_historical_outputs(self):
        before = (self.root / 'output/paper.pdf').read_bytes()
        with patch.object(resume, 'ROOT', self.root):
            plan = resume.build(1, dry_run=True)
            self.assertEqual(plan['result'], 'planned')
            self.assertEqual(plan['output_directory'], 'runtime/build/0001')
            with self.assertRaises(verify.ProjectError):
                resume.build(1, out_name='output', dry_run=True)
            with self.assertRaises(verify.ProjectError):
                resume.build(2, dry_run=True)
        self.assertEqual(before, (self.root / 'output/paper.pdf').read_bytes())
        self.assertFalse((self.root / 'runtime').exists())

    def test_doctor_does_not_equate_binary_presence_with_readiness(self):
        def which(name):
            return '/fake/' + name if name in ('xelatex', 'bibtex', 'kpsewhich') else None
        with patch.object(resume.shutil, 'which', side_effect=which), patch.object(resume, 'build_environment', return_value={}), patch.object(resume, 'ROOT', self.root), patch.object(resume, 'run_probe', return_value={'returncode': 1, 'stdout': '', 'stderr': 'missing resources'}):
            result = resume.doctor()
        self.assertTrue(result['commands']['xelatex']['binary_found'])
        self.assertFalse(result['compile_ready'])
        self.assertFalse(result['network_or_installation_attempted'])

    def test_commands_work_after_directory_move_and_from_other_cwd(self):
        # The entrypoint resolves the project from __file__, not the shell cwd.
        import subprocess
        for name in ('resume.py', 'verify_project.py'):
            shutil.copy2(Path(__file__).resolve().parents[1] / name, self.root / name)
        moved = self.root / 'a project with spaces'
        moved.mkdir()
        for name in ('resume.py', 'verify_project.py', 'handoff_state.json', 'math_translation', 'output'):
            shutil.move(str(self.root / name), str(moved / name))
        run = subprocess.run([sys.executable, str(moved / 'resume.py'), 'status', '--json'], cwd=Path(self.temp.name).parent, text=True, capture_output=True)
        self.assertEqual(run.returncode, 0, run.stderr)
        data = json.loads(run.stdout)
        self.assertEqual(data['completed_count'], 1)
        self.assertTrue(data['records'][0]['entrypoint_present'])


if __name__ == '__main__':
    unittest.main()
