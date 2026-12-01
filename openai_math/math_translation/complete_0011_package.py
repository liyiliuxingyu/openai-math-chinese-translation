#!/usr/bin/env python3
"""Record completed manuscript 011 and package editable sources after final QA.

Preparing or importing this module has no side effects. Run it only after the
final visual reports and successful PDF Library receipts have been recorded.
The script prepares the ZIP/progress upload request; it does not upload files.
"""
from datetime import datetime, timezone
from pathlib import Path
import hashlib
import json
import re
import zipfile


ROOT = Path(__file__).resolve().parent
OUT = ROOT.parent / "output"
QA = ROOT / "qa/0011"
TARGET = ROOT / "translated/0011"
COMMIT = "4eaee87548250b2682affda7d05d947c05554bae"
PROGRESS_LIBRARY_ID = "libfile_fde3_f-4e213d71b5d48191aa97320dfee84e02_49ac57203c0c81918f3630f0324dcb35"
PROGRESS_EXPECTED_VERSION = 7
PAPER_FILENAME = "011_Goldfeld的解析密度猜想与椭圆曲线的2-逆命题_中文全译.pdf"
COMBINED_FILENAME = "OpenAI_math_中文全译_第001至011篇_合订本.pdf"
ARCHIVE_FILENAME = "OpenAI_math_第011篇_译稿与续译清单.zip"


def read(path):
    return json.loads(path.read_text())


def write(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n")


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    # Perform preflight checks before changing progress, catalog or manifests.
    validation = read(QA / "final_validation.json")
    visual = validation["visual_review"]
    assert isinstance(visual, dict) and visual["result"] == "pass"
    assert not visual.get("unresolved_issues", [])
    assert not validation["errors_undefined_references_missing_glyphs_overfull_warnings"]
    assert validation["sequence"] == 11 and validation["source_commit"] == COMMIT
    assert validation["source_original_pdf_pages"] == 130
    assert validation["main_sections"] == 14 and validation["body_math_fragments"] == 4745
    assert validation["source_tex_files"] == 15 and validation["translated_tex_files"] == 16
    assert validation["all_anchors_and_environment_counts_equal"]
    assert validation["all_body_mathematics_equal_after_documented_text_translation"]
    assert validation["combined_page_text_exactly_matches_source_pdfs"]
    assert validation["combined_link_targets_valid"]
    refs = validation["references"]
    assert refs["database_entries"] == refs["titles"] == 96 and refs["cited_entries"] == 82
    assert refs["booktitles"] == 6 and refs["original_titles_retained"]
    assert refs["original_math_fragments_removed"] == 0
    formula_text = read(QA / "all_math_text_translations.json")
    assert formula_text["formula_count"] == 4 and formula_text["condition_count"] == 6
    assert formula_text["entries"][0]["file"] == "sections/01-nonvanishing.tex"
    rendered_bib = read(QA / "rendered_bibliography_math_audit.json")
    assert rendered_bib["result"] == "pass" and rendered_bib["all_rendered_entries_covered"]
    assert rendered_bib["rendered_entries_audited"] == 82
    assert rendered_bib["bbl_sha256"] == sha(TARGET / "main.bbl")
    assert rendered_bib["pdf_sha256"] == sha(TARGET / "main.pdf")

    records = read(QA / "prepared_publication_records.json")
    assert records["paper"]["sequence"] == 11
    assert records["paper"]["filename"] == PAPER_FILENAME
    assert records["combined"]["filename"] == COMBINED_FILENAME
    assert records["paper"]["sha256"] == sha(TARGET / "main.pdf")
    assert visual["pdf_sha256"] == records["paper"]["sha256"]
    assert visual["pages_actually_viewed"] == list(range(1, records["paper"]["pages"] + 1))
    receipts = read(ROOT / "library_0011_pdf_receipts.json")["results"]
    assert len(receipts) == 2
    assert all(r["status"] == "succeeded" and r["local_metadata_applied"] for r in receipts)
    for record in records.values():
        assert sha(Path(record["path"])) == record["sha256"]
        matching = [r for r in receipts if r["local_path"] == record["path"]]
        assert len(matching) == 1
        receipt = matching[0]
        record["library_file_id"] = receipt["library_file_id"]
        record["library_url"] = (
            "https://chatgpt.com/library?file_id=" + receipt["library_file_id"] + "&account_id=personal"
        )

    catalog = read(ROOT / "source_catalog/catalog.json")
    assert len(catalog) == 721
    item = next(p for p in catalog if p["sequence"] == 11)
    next_item = next(p for p in catalog if p["sequence"] == 12)
    assert item["title_en"] == "Goldfeld's analytic density conjecture and the 2-converse for elliptic curves"
    assert next_item["title_en"] == "The mean analytic rank of quadratic twists of elliptic curves"
    assert item["source_commit"] == COMMIT and len(item["source_files"]) == 18
    translated_files = sorted(
        str(p.relative_to(TARGET)) for p in TARGET.rglob("*") if p.suffix in {".tex", ".bib"}
    )
    assert sum(f.endswith(".tex") for f in translated_files) == 16
    assert sum(f.endswith(".bib") for f in translated_files) == 1
    header = (QA / "translation_header.txt").read_text()
    assert all((TARGET / f).read_text().startswith(header) for f in translated_files)
    assert (TARGET / "LICENSE").read_bytes() == (ROOT / "source_catalog/LICENSE").read_bytes()
    source_tex = sorted((QA / "source_parts").rglob("*.tex"))
    assert len(source_tex) == 15
    assert sum(len(re.findall(r"\\begin\{proof\}", p.read_text())) for p in source_tex) == 95
    assert sum(len(re.findall(r"\\section\{", p.read_text())) for p in source_tex) == 14
    assert sum(p.read_text().count(r"\begin{figure}") for p in source_tex) == 1

    source_checks = []
    for f in item["source_files"]:
        p = ROOT / "originals" / f["path"]
        data = p.read_bytes()
        git_sha = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        assert git_sha == f["sha"], f["path"]
        # Recompute the complete integrity record, retaining byte sizes.
        source_checks.append({
            "path": f["path"], "git_blob_sha1": git_sha,
            "sha256": hashlib.sha256(data).hexdigest(), "size_bytes": len(data),
        })
    assert len(source_checks) == 18
    completion = read(QA / "translation_completion.json")
    assert completion["all_sections_full_translation"] and completion["all_proofs_included"]
    assert completion["source_proof_environments"] == 95
    assert completion["semantic_review"] == "pass"
    assert read(QA / "final_english_review.json")["result"] == "pass"
    semantic = read(QA / "semantic_review_index.json")
    assert semantic["result"] == "pass" and semantic["all_translated_content_independently_reviewed"]
    for row in semantic["files"]:
        assert sha(TARGET / row["file"]) == row["translation_sha256"], row["file"]

    progress_output = OUT / "OpenAI_math_全库翻译进度_721篇.json"
    saved_progress = [r for r in read(ROOT / "saved_deliverables.json")
                      if r["local_path"] == str(progress_output)]
    assert len(saved_progress) == 1
    old_progress = saved_progress[0]
    assert old_progress["library_file_id"] == PROGRESS_LIBRARY_ID
    assert old_progress["current_version_number"] == PROGRESS_EXPECTED_VERSION
    manifest = read(ROOT / "publication_manifest.json")
    prior = [p for p in manifest["papers"] if p["sequence"] <= 10]
    assert sorted(p["sequence"] for p in prior) == list(range(1, 11))
    prior_pages = sum(p["pages"] for p in prior)
    assert records["combined"]["pages"] == prior_pages + records["paper"]["pages"]
    progress = read(ROOT / "progress.json")
    assert progress["source_commit"] == COMMIT
    now = datetime.now(timezone.utc).isoformat()

    old_combined = manifest["combined"]
    manifest["papers"] = [p for p in manifest["papers"] if p["sequence"] != 11] + [records["paper"]]
    manifest["papers"].sort(key=lambda p: p["sequence"])
    manifest["combined"] = records["combined"]
    if old_combined["filename"] != records["combined"]["filename"]:
        manifest.setdefault("previous_combined", []).append(old_combined)
    item.update({
        "status": "complete", "title_zh": records["paper"]["title_zh"],
        "translated_pages": records["paper"]["pages"], "output_pdf": records["paper"]["path"],
        "completed_tex_files": [f for f in translated_files if f.endswith(".tex")],
        "completed_bibliography_files": [f for f in translated_files if f.endswith(".bib")],
        "validation": {"compiled": True, "visual_review": True, "complete_document": True,
                       "math_and_references_checked": True, "independent_proof_verification": False},
        "completed_utc": now, "library_file_id": records["paper"]["library_file_id"],
        "library_url": records["paper"]["library_url"],
    })
    progress.update({
        "finished_papers": 11, "active_batch": [], "next_sequence": 12,
        "last_updated_utc": now, "state": "in_progress", "remaining_current_catalog_papers": 710,
        "completed_sequences": list(range(1, 12)), "next_paper": next_item["title_en"],
        "total_translated_pdf_pages": records["combined"]["pages"], "combined_pdf": records["combined"],
    })
    assert sum(p["status"] == "complete" for p in catalog) == 11
    assert progress["total_translated_pdf_pages"] == sum(p["pages"] for p in manifest["papers"])
    completion["publication_status"] = (
        "Complete translation: all prose, proofs, bibliography, mathematical transcription, "
        "compilation and complete-page visual review passed; no independent proof verification."
    )
    status = read(QA / "translation_status.json")
    status.update({
        "state": "complete", "files": {f: "complete" for f in translated_files},
        "note": "Full manuscript: all fourteen sections, all ninety-five proof environments and other proof arguments, one native editable figure, and all 96 bibliography entries plus six booktitles translated (82 entries actually cited). Translation, transcription, compilation and full-page visual checks passed; this is not independent proof verification.",
        "completed_utc": now, "pdf_sha256": records["paper"]["sha256"],
        "translated_pages": records["paper"]["pages"],
    })
    write(ROOT / "publication_manifest.json", manifest)
    write(ROOT / "source_catalog/catalog.json", catalog)
    write(ROOT / "progress.json", progress)
    write(QA / "translation_completion.json", completion)
    write(QA / "translation_status.json", status)
    write(QA / "source_integrity.json", {
        "source_commit": COMMIT, "all_18_original_files_match_catalog_git_blob_ids": True,
        "files": source_checks,
    })
    published = dict(progress)
    published["状态说明"] = {
        "complete": "全文翻译、公式与引用检查、PDF编译和排版检查已完成",
        "translation_in_progress": "翻译进行中，尚未满足全文交付条件",
        "source_downloaded_pending_translation": "原文已备齐，尚未翻译", "pending": "待翻译",
    }
    public_keys = ["sequence", "family_id", "family_title", "title_en", "source_dir", "pdf_path",
                   "status", "source_commit", "title_zh", "original_pages", "translated_pages",
                   "library_file_id", "library_url"]
    published["papers"] = [{k: p[k] for k in public_keys if k in p} for p in catalog]
    published["deliverables"] = manifest
    write(progress_output, published)

    readme = f'''OpenAI math 第011篇中文全译：阅读与编译说明

论文：Goldfeld 的解析密度猜想与椭圆曲线的 2-逆命题
原题：{item['title_en']}
作者：OpenAI
原稿日期：2026年10月7日
中文翻译与排版日期：2026年11月14日
原文 PDF：130 页；中文 PDF：{records['paper']['pages']} 页。
来源：https://github.com/openai/math/tree/{COMMIT}/{item['source_dir']}
固定提交：{COMMIT}
许可证：Apache License 2.0（见 LICENSE）。全部译文 TeX 和 BibTeX 文件均标注修改声明。

一、完整性
本篇包含原文全部14节正文、全部95个proof环境中的证明及其余环境外的完整论证。
原文的一幅pict2e图以可编辑形式保留，只翻译两处文字标签，几何命令逐字相同。
所有公式、定理、证明、限定条件、引用与原文说明均保留，没有以摘要代替原文。
参考文献数据库96条条目全部附中文题名，6个论文集题名也附中文译名；原文实际引用82条，排版顺序保持不变。
作者、原题、出版信息和链接均保留。
文中数学主张依原作者表述呈现；翻译、公式转录与排版核验不构成对原证明正确性的独立验证。
正文及摘要共有{validation['body_math_fragments']}个数学片段，均完成规范化转写对照。
原始检查器的预期差异来自4条完整公式中的6处自然语言条件：非消失一节的squarefree、fundamental、odd, squarefree，以及Heegner一节的new。
完整对应记录于qa/0011/all_math_text_translations.json；公共检查器未修改。
应用明确的文字映射后，所有数学内容对应一致。其他公式内自然语言翻译记录于各分工自查报告。
双语参考文献额外重复{refs['math_fragments_duplicated_in_bilingual_titles']}个题名内数学片段，无原文数学片段缺失。
公式编号、引用键、引用目标、URL及环境数量经过检查。
中文题名有大小写保护，全部82条实际排版参考文献已逐项核对数学记号。
原始18个文件均与固定目录的Git blob标识匹配，字节数及SHA256保存在source_integrity.json。
全部译文经过独立交叉审校，最终完成{validation['compiled_passes']['xelatex']}轮XeLaTeX及{validation['compiled_passes']['bibtex']}次BibTeX编译，并逐页视觉审校。

二、文件
output/：本篇完整中文PDF。
translated/0011/：可编辑中文LaTeX源文件，共16个TeX及1个BibTeX；入口main.tex；translation_note.tex为译本说明。
translated/0011/references.bib：完整双语参考文献数据库。
originals/：来自固定提交、经Git blob校验的原始README、15个TeX、1个BibTeX和PDF，共18文件。
qa/0011/source_parts/：用于逐项核验的原始build目录副本，保留英文原文。
qa/0011/：公式、引用、术语、交叉语义审校及排版核验记录。
source_catalog/：721篇当前稿件与373个结果族的固定目录快照；历史及撤回版本另行记录。
progress.json / publication_manifest.json：累计进度及已交付文件信息。

三、编译
使用支持中文的TeX Live及XeLaTeX，需ctex、xeCJK、Fandol、pict2e及源文件列出的标准宏包。
文档采用ctexart默认字体设置、11pt、A4和20mm页边距，不自定义字体。
在translated/0011目录依次运行：
  xelatex -interaction=nonstopmode -halt-on-error main.tex
  bibtex main
  xelatex -interaction=nonstopmode -halt-on-error main.tex
  xelatex -interaction=nonstopmode -halt-on-error main.tex
  xelatex -interaction=nonstopmode -halt-on-error main.tex
也可在本包根目录运行：python3 build_translations.py 0011

四、续译位置
已完成：第001至011篇，共11/721篇，累计{records['combined']['pages']}页；余710篇。
前10篇累计页数为{prior_pages}，本篇及合订本页数取自最终交付记录。
下一篇：第012篇 {next_item['title_en']}
中文题名：椭圆曲线二次扭曲的平均解析秩
路径：{next_item['pdf_path']}
只有全文、所有证明、参考文献、公式/引用核查、编译和排版审校全部完成后，才能将稿件标记为complete。
'''
    readme_path = ROOT / "README_第011篇_阅读与编译说明.txt"
    readme_path.write_text(readme)
    entries = {}

    def add(path, arc=None):
        assert path.is_file(), path
        name = arc or str(path.relative_to(ROOT))
        assert name not in entries, name
        entries[name] = path

    for name in translated_files:
        add(TARGET / name)
    add(TARGET / "LICENSE")
    # Catalog allowlist prevents accidental inclusion of original build caches.
    for f in item["source_files"]:
        add(ROOT / "originals" / f["path"])
    for name in ["LICENSE", "catalog.json", "snapshot.json", "CONTENTS.md", "README.md",
                 "history.md", "extra_pdfs.json", "preprints_tree_nosizes.json"]:
        add(ROOT / "source_catalog" / name)
    add(ROOT / "source_catalog/LICENSE", "LICENSE")
    for name in ["progress.json", "publication_manifest.json", "build_translations.py", "render_qa.py",
                 "scripts/check_translation.py", "scripts/check_0011_bibliography.py", "qa/terminology.json",
                 "translate_0011_references.py", "prepare_0011_audit.py", "complete_0011_visual.py", "finalize_0011_pdfs.py",
                 "complete_0011_package.py"]:
        add(ROOT / name)
    for name in ["bibliography_order_original/original.bbl", "bibliography_order_original/original.blg"]:
        add(QA / name)
    add(readme_path, "README_阅读与编译说明.txt")
    add(Path(records["paper"]["path"]), "output/" + records["paper"]["filename"])
    for p in sorted((QA / "source_parts").rglob("*")):
        if p.is_file():
            add(p)
    exclude = {"archive_contents.json", "package_verification.json", "prepared_publication_records.json",
               "semantic_review_root_partial.json", "root_initial_math_check.json", "root_partial_check.json", "reference_work.json"}
    for p in sorted(QA.rglob("*")):
        if (p.is_file() and p.suffix in {".json", ".txt"} and p.name not in exclude
                and "source_parts" not in p.parts and "_partial" not in p.stem
                and not any(s in p.parts for s in ("tmp", "drafts", "__pycache__"))):
            add(p)
    assert sum(n.startswith("translated/0011/") and n.endswith(".tex") for n in entries) == 16
    assert sum(n.startswith("translated/0011/") and n.endswith(".bib") for n in entries) == 1
    assert sum(n.startswith("originals/") for n in entries) == 18
    contents = {
        "filename": ARCHIVE_FILENAME, "completed_sequence": 11,
        "full_translated_tex_files": 16, "full_translated_bib_files": 1, "original_files": 18,
        "files": [{"path": n, "size_bytes": p.stat().st_size, "sha256": sha(p)}
                  for n, p in sorted(entries.items())],
        "note": "This index omits its own checksum. Audit source parts retain the original language verbatim. Incomplete translations, temporary drafts, compilation caches and platform runtimes are excluded.",
    }
    write(QA / "archive_contents.json", contents)
    add(QA / "archive_contents.json")
    archive = OUT / ARCHIVE_FILENAME
    with zipfile.ZipFile(archive, "w", zipfile.ZIP_DEFLATED, compresslevel=6) as z:
        for name, p in sorted(entries.items()):
            z.write(p, name)
    with zipfile.ZipFile(archive) as z:
        assert z.testzip() is None and len(z.namelist()) == len(entries)
    write(QA / "package_verification.json", {
        "filename": archive.name, "files": len(entries), "bytes": archive.stat().st_size,
        "sha256": sha(archive), "zip_crc_check": "pass", "translated_tex_files": 16,
        "translated_bib_files": 1, "source_files_verified_against_git_blob_ids": 18,
    })
    request = {"uploads": [
        {"local_path": str(archive), "purpose": "create_library_file", "library_artifact_type": "other"},
        {"local_path": str(progress_output), "purpose": "replace_library_file",
         "library_file_id": PROGRESS_LIBRARY_ID, "expected_current_version": PROGRESS_EXPECTED_VERSION,
         "version_reason": "完成第011篇全文，累计11/721篇，下一篇012，更新单篇PDF和第001至011篇合订本信息。"},
    ]}
    write(ROOT / "upload_0011_sources_request.json", request)
    print(json.dumps({
        "completed": progress["completed_sequences"], "remaining": 710, "next": 12,
        "total_pages": records["combined"]["pages"], "archive": str(archive),
        "archive_files": len(entries), "archive_bytes": archive.stat().st_size,
        "source_integrity": "18/18 matched Git blob IDs with byte sizes retained",
    }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
