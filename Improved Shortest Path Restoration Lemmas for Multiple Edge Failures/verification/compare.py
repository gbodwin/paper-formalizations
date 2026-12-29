"""Fail if an exported statement, source anchor, module or dependency path is missing."""
from pathlib import Path
import json, re, sys
paper, build = map(Path, sys.argv[1:])
decl = json.loads((build / "declarations.json").read_text())
g = {s["name"]:s for s in decl}
modules = [t.split()[1] for t in (paper/"Restoration.lean").read_text().splitlines()]
assert len(decl) == len(g) and {d["module"] for d in decl} == set(modules)
audit = (build/"axioms.log").read_text()
assert f"Recursive axiom check passed for {len(g)} declarations in {len(modules)} modules" in audit
manual = re.findall(r'^#print axioms (\S+)',(paper/"verification/AxiomAudit.lean").read_text(),re.M)
assert len(set(manual)) == len(manual) == 109
index = {}
for n in manual:
    d = g[n]
    src = (paper/(d["module"].replace(".","/")+".lean")).read_text().splitlines()
    expected = "def" if n == "Restoration.Greedy.alternating" else "theorem"
    assert d["kind"] == expected and d["type"] and "⋯" not in d["type"],(n,d["type"])
    assert 1 <= d["line"] <= d["last"] <= len(src)
    assert n.rsplit(".",1)[-1] in src[d["line"]-1],(n,src[d["line"]-1])
    index[n] = d
def reach(n):
    seen = set()
    todo = [n]
    while todo:
        x = todo.pop()
        if x not in seen:
            seen.add(x)
            todo.extend(g[x]["deps"])
    return seen
need = {
 "Reading.scan_minimum": ["Reading.scan_iff","Reading.realize","Reading.scan_append","Reading.split_scan","Reading.Route.walk","Ordered.exact_minimum","Ordered.uses_iff","Ordered.orders","Relax.cover"],
 "Reading.output_witness": ["Work.end_to_end","Work.passes_eq","Work.reduce_spec","theorem26","Path.valid_result","lemma24","Search.bracket","Rows.adjacencies"],
 "Ordered.lemma25_general": ["Ordered.formula_work","Ordered.via_work","Ordered.criterion","Ordered.exact_minimum","Ordered.orders","Ordered.threshold","Ordered.same_case","Ordered.uses_iff","Ordered.via_spec","Ordered.Exact.choose","Ordered.Exact.join","Walk.split","Work.ask_spec","Relax.cover","Walk.trim"],
 "Ordered.algorithm1": ["Ordered.active_entry","Ordered.active_row","Work.test25","Ordered.criterion","Ordered.formula_work"],
 "Ordered.certificates": ["Ordered.allRows_eq","Ordered.exact_minimum","Work.reduction24","lemma20","lemma25"],
 "Ordered.overview": ["Greedy.exact_exists","Greedy.exact_charge","Rows.adjacencies","Path.Valid.minimum","Path.Valid.min_certified"],
 "Work.test25": ["lemma25","Work.entry_spec","Work.ask_spec","Relax.query_work","Relax.run_spec","Relax.cover","Walk.trim"],
 "Work.reduction24": ["lemma24","Work.reduce_spec","Work.loop_spec","Work.update_eq","Work.update_work","Work.tables_eq","Work.entry_spec","Work.ask_spec","query_bound"],
 "Work.vertices_faults": ["Work.edges","Work.poly_mono","Work.end_to_end","Work.trace_cost","Work.passes_eq","Work.reduce_spec","Work.loop_spec","Work.update_eq","Work.tables_eq","Relax.query_work","Relax.cover","Walk.trim","Search.runtime","theorem26","Search.bracket","Path.positive_simple","lemma25","Rows.adjacencies","strict_count"],
 "Gadget.lemma14_any": ["Gadget.lemma14","Path.Contains.transfer","Path.width_count","Bound.rev"],
 **{'theorem4_upper': ['Greedy.exact_exists', 'Greedy.partition', 'Rows.adjacencies', 'Greedy.exact_charge', 'strict_count', 'Rows.corollary22', 'lemma20'], 'theorem6': ['Greedy.alternating', 'Greedy.size_bound', 'Greedy.exact_charge', 'Rows.adjacencies', 'strict_count'], 'theorem4_lower': ['Net.valid', 'Net.simple', 'Gadget.no_partition', 'Gadget.lemma14', 'Gadget.half_bound', 'Gadget.left_two', 'Gadget.right_two', 'Net.protected_walk', 'Net.lane_exists'], 'Gadget.proposition12': ['Gadget.proposition13', 'Gadget.lemma14'], 'Gadget.corollary15': ['remark11', 'Gadget.proposition13'], 'theorem7': ['theorem26'], 'theorem8': ['theorem26'], 'theorem26': ['Search.bracket', 'Search.run_spec', 'Rows.adjacencies', 'Rows.faultReduce_count', 'lemma24', 'lemma25', 'Path.unit_pass', 'strict_count'], 'Search.runtime': ['Search.measured_spec', 'Search.trace_spec', 'theorem26', 'Search.total_charge', 'query_bound', 'Path.Simple.size']},
 "lemma24_cost": ["lemma25","lemma20","reduceLoop_spec","round_spec","swapSet_shrinks","query_bound"],
 "lemma24_exists": ["lemma24","distances_exist","matcher_exists","Walk.trim","hall_iff"],
 "Rows.lemma21":["Rows.clash","Rows.separation","Access.short","Walk.fault_cost"],
 "Rows.lemma23":["Rows.clash","Rows.separation","Access.short","Walk.fault_cost"],
 "Rows.corollary22":["Rows.double_count","Rows.four","Rows.visits_le"],
 "Greedy.exact_charge":["Rows.rejected_count","Rows.certified_count","Path.Valid.minimum","lemma20","hall_iff","Base.atFault"],
 "Greedy.charge_cap":["Rows.corollary22"],
 "Greedy.exact_exists":["Greedy.exists_of","Path.unit_valid"],
 "Rows.faultReduce_count":["lemma24","lemma25","Rows.charge_lower"],
 "Exception.exceptional_edge":["Exception.lower","Exception.delete_left"],
 "Alternating.metric":["tight_step"]
}
for n, deps in need.items():
    closure = reach("Restoration."+n)
    missing = [p for p in deps if "Restoration."+p not in closure]
    assert not missing,(n,missing)
for m in modules:
    assert f"replaying {m}" in (build/(m+".replay")).read_text().splitlines()
with (build/"dependencies.txt").open("w") as out:
    for n in sorted(index):
        r = reach(n)
        print(n,len(r),"reachable local declarations including root",file=out)
        for k in sorted(r):
            if g[k]["kind"]=="theorem" and g[k]["line"]:
                print(" ",k,file=out)
(build/"statements.json").write_text(json.dumps(index,indent=2,ensure_ascii=False)+"\n")
print("PASS",len(index),"mapped declaration signatures,",sum(map(len,need.values())),"dependency paths,",len(modules),"exact replays")
