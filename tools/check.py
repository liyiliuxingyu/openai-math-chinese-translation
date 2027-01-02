"""Run from checkout root. Compare reviewed sources, the newly built aux files and all formal references."""
from pathlib import Path
import hashlib, json, subprocess, sys, os, re
from tempfile import TemporaryDirectory
import shutil

ROOT = Path('paper_updates')
def read(path):
    return path.read_text(encoding='utf-8')
def run(*args, cwd=None):
    subprocess.run(args, cwd=cwd, check=True)
def indexes(path):
    data = read(path)
    return (dict(re.findall(r'\\newlabel\{([^}]+)\}\{\{([^}]*)\}', data)),
            dict(re.findall(r'\\bibcite\{([^}]+)\}\{(.+)\}', data)))
def merge_indexes(*parts):
    result = ({}, {})
    for part in parts:
        for a, b in zip(result, part):
            if a.keys() & b.keys():
                raise ValueError("Duplicate key in combined report")
            a.update(b)
    return result


RR_SOURCE = "4451ae992822dce548aab3df5862002a4883bafec0f4478838a4e368aac8f36f"
# Sorted label and citation maps of the untouched 0758 source on TeX Live 2026.
# Page numbers and translated titles are outside the maps returned by indexes().
RR_INDEXES = "c753bffd2b970a26c3737a93a3fcef10ebdb5f89374e9d6ef3d6edaed62e30af"
GALOIS_INDEXES = "561ff209c0c44d4d1e7643ba5c52088497163ead6b972730bcda4d4f59b88b86"
PERIOD_INDEXES = "8d61b7392b6d925fec1fb3ea0e258916f40f38ae844ad8feaba388108420272e"
LFUNCTION_INDEXES = "419e86c2e69fb8c2d966c3a1c5b417b898248065ed06c34c9580bb775ddab8ac"
VOLUMES_INDEXES = "cfd7d7bd619a9b0ad3e07c7267167e56688e7a63df10f492f4d2df0c8fba3611"
SPECTRAL_FLOW_INDEXES = "dc1da547728f591cdf4bd39579d911288e487a3fb6504219959daa4d6cc0d44d"
HIGGS_INDEXES = "5a47916cfd504c92f6fb854a101e37508c2092cad81d242bd8cfd57f5be3cecf"
LANGLANDS_INDEXES = "5c54b424deb6f71e7dcf7d65ba23119c14df71331511a4ba17f9578dbd4b57c9"
ELLIPTIC_INDEXES = "2322b72432e9138be88d1cd473dd7822be82d914dfeae06bae7d5e64d2c28334"
TRANSFER_INDEXES = "b1c86e0e0d56b2fe09d68562cabbf7fe70700a6d5e9cc0b70e6d4da0759e0ebc"
SOURCE_INDEXES = {758: RR_INDEXES, 759: GALOIS_INDEXES, 760: PERIOD_INDEXES, 762: LFUNCTION_INDEXES,
                  782: HIGGS_INDEXES, 784: LANGLANDS_INDEXES,
                  789: VOLUMES_INDEXES, 796: ELLIPTIC_INDEXES,
                  798: SPECTRAL_FLOW_INDEXES, 804: TRANSFER_INDEXES}


def rr_scratch_tex(source):
    """Make the environment type explicit for shared counters on older TeX Live."""
    if hashlib.sha256(source).hexdigest() != RR_SOURCE:
        return source
    # The article already imports etoolbox and cleveref. Keep the hook local
    # to each environment. Do not change the counter, label keys or aux data.
    names = re.findall(rb"(?m)^\\newtheorem\{([a-z]+)\}\[theorem\]", source)
    hooks = [rb"\AtBeginEnvironment{" + name + rb"}{\crefalias{theorem}{" + name + b"}}"
             for name in names]
    begin = rb"\begin{document}"
    if len(names) != 6 or source.count(begin) != 1:
        raise ValueError("0758 theorem declarations or document entry changed")
    return source.replace(begin, b"\n".join([*hooks, begin]))


def compare_indexes(index, original, translation, review):
    """Keep both equality checks strict and identify divergent aux records in CI."""
    expected = (review["numbered_labels"], review["bibcite_count"])
    if original == translation and tuple(map(len, original)) == expected:
        if index in SOURCE_INDEXES:
            encoded = json.dumps(original, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
            if hashlib.sha256(encoded.encode()).hexdigest() != SOURCE_INDEXES[index]:
                raise ValueError(f"第 {index} 篇英中编译结果均与原版的标签和文献记录不符")
        return
    details = []
    for name, a, b, count in zip(("标签", "引文"), original, translation, expected):
        keys = sorted(k for k in a.keys() | b.keys() if a.get(k) != b.get(k))
        details.append(f"{name} 英 {len(a)}，中 {len(b)}，记录 {count}，差异 {len(keys)}")
        for key in keys[:15]:
            details.append(f"{key!r:.120} 英 {a.get(key)!r:.120}，中 {b.get(key)!r:.120}")
    raise ValueError(f"第 {index} 篇标签、编号或文献引用变化，" + " / ".join(details))


def build(source, engine, entry, target):
    shutil.copytree(source, target)
    # 0240. Rebuild both manuscripts first. pdfpages does not propagate
    # the embedded documents' labels and citations into the driver aux.
    components = []
    if engine == "pdflatex" and entry == "main" and r"\includepdf[" in read(source / "main.tex"):
        from structure import report_inputs
        report_inputs(source, {p.relative_to(source).as_posix() for p in source.rglob("*.tex")})
        with TemporaryDirectory() as tmp:
            for part, compiler in (("summary", "xelatex"), ("part-1", "pdflatex")):
                folder = Path(tmp) / part
                components.append(build(source, compiler, part, folder))
                shutil.copyfile(folder / (part + ".pdf"), target / (part + ".pdf"))
    # 0239 reads exactly one sibling .tex file. Keep the relative input
    # layout in the temporary build, without touching either source tree.
    if engine == "pdflatex" and source.name == "manuscript" and (
            r"\input{../references/references}" in read(source / (entry + ".tex"))):
        refs = target.parent / "references"
        refs.mkdir()
        shutil.copyfile(source.parent / "references/references.tex", refs / "references.tex")
    # 0222 stores the vector figure alongside the latex/ directory.
    sibling = source.parent / 'figures/reverse_paths.pdf'
    if engine == 'pdflatex' and source.name == 'latex' and sibling.is_file():
        (target / 'figures').mkdir(exist_ok=True)
        shutil.copyfile(sibling, target / 'figures/reverse_paths.pdf')
    # Use the upstream vendored pdfTeX table, as 0158's build expects.
    glyphs = target/'vendor/texdeps/texmf/tex/generic/pdftex/glyphtounicode.tex'
    if engine == 'pdflatex' and glyphs.is_file():
        dest = target/'glyphtounicode.tex'
        if dest.exists() or hashlib.sha256(glyphs.read_bytes()).hexdigest() != (
            'd60a4ce13159e674114982753354dae758da06760f7b6be220da8caa3a144ce8'
        ):
            raise ValueError('Unexpected vendored glyph table')
        shutil.copyfile(glyphs, dest)
    # In 0151 the published PDF reads "Assumption 7.2" on page 115.
    # Some cleveref installations lack the name. Work only on the temporary copy.
    tex = target / (entry + ".tex")
    if engine == "pdflatex" and entry == "main":
        raw = tex.read_bytes()
        prepared = rr_scratch_tex(raw)
        if prepared != raw:
            tex.write_bytes(prepared)
    if engine == "pdflatex" and hashlib.sha256(tex.read_bytes()).hexdigest() == (
        "46d26e3b757e77d451498ceeaaf73de14b5053acc4e66e6570f852be3d4f45fd"
    ):
        text = read(tex).replace(r"\begin{document}",
                                 r"\Crefname{assumption}{Assumption}{Assumptions}" + "\n" + r"\begin{document}")
        tex.write_bytes(text.encode("utf8"))
    # 0203 has a slightly overfull English bibliography. Adjust paragraph
    # breaking only in the scratch copy, leaving the source and .bbl intact.
    if engine == "pdflatex" and hashlib.sha256(tex.read_bytes()).hexdigest() == (
        "d49baf95730c158392614de4142ae7a5553b22a0da9464d5c332c5777dbdaffe"
    ):
        text = read(tex).replace(r"\bibliographystyle{plain}",
                                 r"\raggedright" + "\n" + r"\bibliographystyle{plain}")
        tex.write_bytes(text.encode("utf8"))
    # The last verification command in the English 0215 appendix is
    # 8.6pt too wide in TeX Live 2026. Only change the scratch copy.
    if engine == "pdflatex" and hashlib.sha256(tex.read_bytes()).hexdigest() == (
        "6565fb64c02e0064feb1bc689de2ca6bf3a696f9042a9eb73621a6392eda3818"
    ):
        text = read(tex).replace(r"\begin{document}",
                                 r"\AddToHook{env/verbatim/begin}{\small}" + "\n" + r"\begin{document}")
        tex.write_bytes(text.encode("utf8"))
    # Only in 0319's temporary English bibliography, allow an extra line
    # break to resolve the 2.11754 pt overflow in the MSS reference.
    if engine == "pdflatex" and hashlib.sha256(tex.read_bytes()).hexdigest() == (
        "609d07f6657751076309b13a2de3dd800abdf48828f8bb24d1a301ff58b59017"
    ):
        # enumiv is still 17 immediately before the 18th numbered entry.
        hook = (r"\AddToHook{cmd/bibitem/before}{\ifnum\value{enumiv}=17\relax"
                r"\rightskip=0pt plus 1.5em\relax\else\rightskip=0pt\relax\fi}")
        style = r"\bibliographystyle{plain}"
        text = read(tex).replace(style, hook + "\n" + style)
        tex.write_bytes(text.encode("utf8"))
    # A full plainnat citation list may shift the table of contents on the third pass.
    passes = 4 if re.search(r'\\bibliographystyle\{(?:plain|abbrv)nat\}', read(source/(entry+'.tex'))) else 3
    for i in range(passes):
        result = subprocess.run([engine, '-no-shell-escape', '-halt-on-error',
                                 '-interaction=nonstopmode', entry+'.tex'],
                                cwd=target, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode:
            print(result.stdout.decode(errors='replace')[-4500:])
            result.check_returncode()
        # An optional .bib can accompany a complete inline bibliography.
        if i == 0 and any(target.rglob('*.bib')) and r'\bibdata{' not in read(target/(entry+'.aux')):
            if r'\begin{thebibliography}' not in read(tex) or (source/(entry+'.bbl')).exists():
                raise ValueError('文献库存在但缺少 BibTeX 指令')
            stored = sorted(k.strip() for p in target.rglob('*.bib')
                            for k in re.findall(r'(?mi)^\s*@\w+\s*\{\s*([^,]+),', read(p)))
            printed = sorted(re.findall(r'\\bibitem(?:\[[^]]*\])?\{([^}]+)\}', read(tex)))
            if not stored or stored != printed:
                raise ValueError('备用文献库与文中著录的键不一致')
        elif i == 0 and any(target.rglob('*.bib')):
            if r'\bibliographystyle{alphaurl}' in read(source/(entry+'.tex')):
                from title_links import prepare
                prepare(target, entry)
            elif r'\bibliographystyle{plainurl}' in read(source/(entry+'.tex')):
                from title_links import prepare_plain
                prepare_plain(target, entry)
            run('bibtex',entry,cwd=target)
            if read(target/(entry+'.bbl')) != read(source/(entry+'.bbl')):
                raise ValueError('BibTeX 著录变化')
    # pdfTeX can emit bytes in the document font encoding (e.g. T1).
    # Escape non-UTF-8 log bytes. Keep all source and .aux decoding strict.
    log = (target/(entry+'.log')).read_bytes().decode('utf-8', errors='backslashreplace')
    issues = re.findall(r'.*(?:Missing character|undefined references|multiply defined|Overfull \\[hv]box|There were undefined citations|Rerun to get cross-references right).*', log)
    if issues:
        raise ValueError(issues)
    return merge_indexes(indexes(target/(entry+'.aux')), *components)
def prefix_continuation(en_text, zh_text, spec):
    """Join an explicitly unfinished single-file translation to its original tail."""
    from structure import MATH, tokens
    if (spec["pending"] != ["main.tex"] or
            hashlib.sha256(zh_text.encode()).hexdigest() != spec["prefix_sha256"]):
        raise ValueError("在译源文件与断点摘要不一致")
    lines = en_text.splitlines(keepends=True)
    through, resume = spec["through_line"], spec["next_line"]
    if not (0 < through < resume <= len(lines) and lines[through-1].strip()
            and lines[resume-1].strip() and not "".join(lines[through:resume-1]).strip()):
        raise ValueError("续译位置有缺行或重叠")
    mark = "% END OF TRANSLATED PREFIX\n\\end{document}\n"
    if not zh_text.endswith(mark) or zh_text.count(r"\end{document}") != 1:
        raise ValueError("在译边界标记异常")
    head = zh_text[:-len(mark)]
    a, b = "".join(lines[:through]), head
    a, b = a[a.index(r"\begin{abstract}"):], b[b.index(r"\begin{abstract}"):]
    if spec["index"] in (759, 760, 762):
        if spec["index"] == 759:
            from synthetic_galois import PREDICATES
        elif spec["index"] == 760:
            from synthetic_periods import PREDICATES
        else:
            from synthetic_lfunctions import PREDICATES
        for old, new in PREDICATES.items():
            a = a.replace(old, new)
    events = re.compile(
        r"\\(?:begin|end|label|(?:[cC]|eq|page)?ref)\{[^}]+\}|"
        r"\\(?:section|part|subsection|subsubsection|paragraph|item|footnote|caption|appendix)\b"
    )
    cites = re.compile(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}")
    for pattern in events, cites:
        if pattern.findall(a) != pattern.findall(b):
            raise ValueError("在译部分的结构、引用或标签顺序有变化")
    left, right = ([tokens(x.group()) for x in MATH.finditer(t)] for t in (a, b))
    if not left or left != right or len(left) != spec["math_count"]:
        raise ValueError("在译部分的公式数量、次序或符号有变化")
    print(f"在译部分至原稿第 {through} 行，共 {len(left)} 个数学片段，未计作成稿。")
    tail = "".join(lines[resume-1:])
    # The English definition in Theorem 29.5 overflows in the Chinese style.
    # Resume the normal layout when that definition has been translated.
    if spec["index"] == 762 and r"L_G^0=\operatorname{Hom}_K(" in tail:
        tail = "\\par\\raggedright\n" + tail
    return head + "\n" + tail


def check_draft(plan):
    """Check a partial manuscript, never package the mixed test output."""
    from structure import compare
    spec = plan["draft"]
    n = plan["next_index"]
    if spec["index"] != n or not spec["pending"] or n in plan.get("deferred_indices", []) or any(p["index"] == n for p in plan["papers"]):
        raise ValueError("无效的在译断点")
    en = ROOT/f"original/{n:04d}/build"
    zh = ROOT/f"translated/{n:04d}"
    listing = json.loads(read(ROOT/f"next-{n}.json"))
    for item in listing["source_files"]:
        path = en.parent/item["path"].removeprefix(listing["source_dir"]+"/")
        data = path.read_bytes()
        if hashlib.sha1(b"blob %d\0"%len(data)+data).hexdigest() != item["sha"]:
            raise ValueError(f"原稿对象不符 {path}")
    if (en/'source/main.tex').is_file():
        en = en/'source'
    prefix = spec.get("kind") == "prefix"
    if prefix:
        if plan["next_line"] != spec["next_line"]:
            raise ValueError("在译原稿起点与主进度不符")
        trial = prefix_continuation(read(en/"main.tex"), read(zh/"main.tex"), spec)
    else:
        report = compare(en, zh, pending=spec["pending"])
        if not report["ok"] or report != json.loads(read(ROOT/spec["report"])):
            raise ValueError(f"在译部分结构不一致 {report['errors'][:10]}")
    with TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        mixed = tmp/"inputs"
        shutil.copytree(zh, mixed)
        if prefix:
            (mixed/"main.tex").write_bytes(trial.encode())
        else:
            for file in spec["pending"]:
                (mixed/file).parent.mkdir(parents=True,exist_ok=True)
                shutil.copyfile(en/file,mixed/file)
        a = build(en, "pdflatex", "paper" if (en/"paper.tex").is_file() else "main", tmp/"en")
        b = build(mixed, "xelatex", "main", tmp/"test")
        if n >= 135:
            from cmex import repair
            repair(tmp/"test/main.pdf",tmp/"copyable.pdf")
        compare_indexes(n, a, b, spec)
        print(f"在译 {n}，尚未翻译的部分仅在临时目录中使用英文原文试编，不计入全文。")

def compare_printed_source(original, rebuilt, translation, *, numbered=0):
    """Check releases with title-linked citations against the actual upstream PDF."""
    import fitz
    def urls(d):
        return {x["uri"] for page in d for x in page.get_links() if x["kind"] == fitz.LINK_URI}
    def words(d):
        return [re.sub(r"\s+", "", page.get_text()) for page in d]
    with fitz.open(original) as source, fitz.open(rebuilt) as check, fitz.open(translation) as zh:
        if not urls(source) == urls(check) == urls(zh):
            raise ValueError("英中 PDF 外链目标不同")
        # Page breaks and math glyph extraction depend on TeX Live and fonts.
        # Check the printed citation order across releases in every environment.
        def order(doc):
            raw = "\n".join(page.get_text() for page in doc)
            if numbered:
                # Body citations can start a line. Compare the final list and
                # the ordered distinct link destinations of the printed titles.
                refs = re.findall(r"(?m)^\[(\d+)\]", raw)[-numbered:]
                if refs != [str(i) for i in range(1, numbered + 1)]:
                    raise ValueError("数字文献标签缺失或次序变化")
                targets = list(dict.fromkeys(x["uri"] for page in doc for x in page.get_links()
                                             if x["kind"] == fitz.LINK_URI))
                if len(targets) != numbered:
                    raise ValueError("文献外链数目不符")
                return list(zip(refs, targets))
            refs = raw.rsplit("References\n", 1)[-1]
            return re.findall(r"(?m)^\[([A-Za-z]+[0-9][0-9][a-z]?)\]", refs)
        if not order(source) or order(source) != order(check) or order(source) != order(zh):
            raise ValueError("参考文献标号顺序变化")
        print(f"英文逐页文本去空白后相同 {words(source) == words(check)}，"
              f"英中外链目标 {len(urls(source))} 个，文献标签 {len(order(source))} 个")


def check(row):
    en = ROOT/row['original']
    zh = ROOT/row['entrypoint']
    review = json.loads(read(ROOT/row['review']))
    build_dir = en.parent/'build'
    # Self-contained articles in the arithmetic tensor curve series keep
    # paper.tex beside paper.pdf. Rebuild in a separate temporary tree.
    if not build_dir.exists() and (en.parent/'paper.tex').is_file():
        build_dir = en.parent
    if (build_dir/'source'/('{}.tex'.format(review.get('english_entry', 'paper')))).is_file():
        build_dir = build_dir/'source'
    if (build_dir / 'latex' / (review.get('english_entry', 'paper') + '.tex')).is_file():
        build_dir = build_dir / 'latex'
    if (build_dir/'build/main.tex').is_file():
        build_dir = build_dir/'build'
    if (build_dir/'paper/main.tex').is_file():
        build_dir = build_dir/'paper'
    if (build_dir/'manuscript/main.tex').is_file():
        build_dir = build_dir/'manuscript'
    cmd = [sys.executable, 'tools/structure.py', str(build_dir), str(zh.parent)]
    structural = json.loads(subprocess.check_output(cmd))
    if not structural['ok'] or {k:v for k,v in structural['counts'].items() if v} != {k:v for k,v in review['structure'].items() if v}:
        raise ValueError('结构记录不一致')
    with TemporaryDirectory() as tmp:
        base = Path(tmp)
        en_out, zh_out = base/'en', base/'zh'
        if row['index'] == 136:
            # Both listings must include the very same reviewed source file.
            en_out = base/'original/0136/build'
            zh_out = base/'translated/0136'
            shutil.copytree(en.parent/'verification', en_out.parent/'verification')
        a = build(build_dir, 'pdflatex', review.get('english_entry','paper'), en_out)
        b = build(zh.parent, 'xelatex', 'main', zh_out)
        if row["index"] in {147, 148}:
            compare_printed_source(en, en_out/'main.pdf', zh_out/'main.pdf')
        if row["index"] == 249:
            compare_printed_source(en, en_out/'main.pdf', zh_out/'main.pdf', numbered=17)
        if row["index"] >= 135:
            from cmex import repair
            repair(zh_out/"main.pdf",base/"copyable.pdf")
        compare_indexes(row["index"], a, b, review)
        print(row['index'], structural['counts'], 'aux OK')
def check_manuscripts(rows, jobs):
    """Use a separate process and temporary TeX tree per paper, never share MuPDF threads."""
    if not 1 <= jobs <= 8:
        raise ValueError("MATH_TEX_JOBS 应为 1 至 8 的整数")
    pending = [r for r in rows if r["index"] >= 128]
    if jobs == 1 or len(pending) < 2:
        for row in pending:
            check(row)
        return
    from concurrent.futures import ProcessPoolExecutor, as_completed
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        tasks = {pool.submit(check, r): r["index"] for r in reversed(pending)}
        for item in as_completed(tasks):
            try:
                item.result()
            except Exception as exc:
                for other in tasks:
                    other.cancel()
                raise RuntimeError(f"论文 {tasks[item]} 的独立编译或核对失败") from exc


if __name__ == '__main__':
    run(sys.executable, str(ROOT/'verify.py'))
    plan = json.loads(read(ROOT/'progress.json'))
    lean = json.loads(read(Path('openai_math/lean_zh/manifest.json')))['summary']
    import gzip
    with gzip.open('openai_math/lean_zh/paths.txt.gz', 'rt', encoding='utf8') as f:
        total=sum(1 for line in f if line.strip())
    msg = (f"全文 {plan['completed_count']} / {plan['current_total']}，另列 VP 旧稿。"
           f"合订本 {plan['pages']} 页。Lean 副本 {lean['lean']} / {total}，"
           f"余 {total-lean['lean']} 个文件，已译 {lean['translated']} 处注释。")
    if plan.get("deferred_indices"):
        msg += " 暂未翻译且未收入合订本的篇号为 " + "、".join(map(str,plan["deferred_indices"])) + "。"
    print(msg)
    if os.getenv('GITHUB_STEP_SUMMARY'):
        with open(os.environ['GITHUB_STEP_SUMMARY'], 'a', encoding='utf8') as f:
            print(msg, file=f)
    check_manuscripts(plan["papers"], int(os.environ.get("MATH_TEX_JOBS", "1")))

    if "draft" in plan:
        check_draft(plan)
