"""Generate a source-location index. The prose in Map.md describes scope."""
from pathlib import Path
import re, json
root=Path(__file__).resolve().parent.parent
rows=[
('Definition 1',[[58,63]],'Greedy:cost InGraph dist EFT','EFT'),
('Theorem 1.1',[[82,85]],'','citation only'),
('Theorem 1.2',[[156,158]],'','citation only'),
('Theorem 1.3',[[163,178]],'Regular:isolate linear_term','cited dense bound, linear part checked'),
('Theorem 1.4',[[187,200]],'Density:theorem14 Main:main Exponents:printed₁ both','integer powers'),
('Conjecture 1.5',[[221,226]],'','open'),
('Theorem 1.6',[[243,256]],'Run:theorem16 Driver:execute_cost Costed:costed_nat costed_all Exponents:both','comparison model'),
('Definitions 2 and 3',[[310,316],[338,346]],'Checks:Blocking blocking Basic:Strong Strong.detour','heavier member first'),
('Theorem B.1',[[888,895]],'Lower:theoremB1 Sharp:sharpB1','first term exactly through O(N²) in the growth regime'),
('Theorem 2.1',[[163,177],[397,399]],'Lower:theorem21 Joint:joint21 Budget:prescribed Unconditional:lower21 budget21 Sharp:all_orders sharp21','both terms exactly through O(N) in the growth regime'),
('Algorithm 1, Lemmas 3.1 and C.1',[[410,425],[1043,1056]],'Greedy:greedy correctness Algorithms:test₁ exact_spec lemma31','pseudocode comparison'),
('Algorithm 2, Lemmas 3.2 and C.2',[[429,454],[1057,1072]],'Algorithms:test₂ cutTest_spec lemma32 Hop:search_yes search_no Run:decideCut_spec theorem16 Driver:execute execute_value','two valid cut implementations'),
('Theorem 4.1',[[457,473],[749,827]],'Full:combine Density:arithmetic theorem41','integer powers'),
('Definitions 4 and 5',[[476,483]],'Basic:Alt Free Good','paths'),
('Alternative reductions',[[487,509]],'Density:prune Main:weightOrder sorted','one-sided pruning, no splitting'),
('Lemma 4.2',[[515,529]],'Weak:trim lemma42','positive vertex count'),
('Lemma 4.3',[[531,538]],'Weak:lemma43_bound lemma43','cover count'),
('Lemma 4.4 alternative',[[542,613]],'Sampling:fibers mass sample_bound expectation Full:Good.simple lemma44 Checks:dependent repeated_deletion','averaging repair'),
('Lemma 4.5',[[617,637]],'Peaks:Candidate lemma45','nonempty paths'),
('Lemma 4.6',[[638,748]],'Peaks:Peak.odd Good.parts Dispersion:lemma46 global','floor exponent'),
('Theorem B.2',[[900,902],[924,931]],'Normalize:Window Octagon B2 normalize fromB2 Octagon:Polygon Checks:literal_fails Unconditional:theoremB2','constructed family at unbounded point counts, distinct line witnesses'),
('Corollary B.3',[[935,946]],'Octagon:parity corollaryB3_girth Lower:corollaryB3 Joint:fullB3','apply to order_data from family'),
('Copying and rounding',[[947,1027]],'Lower:rounded fixedCopies Budget:crossing smaller','integer multiplicities'),
('Lemma B.4',[[1028,1041]],'Octagon:lift project siblings sibling_size lemmaB4 forced','stretch at most 14')]
rows.extend([
('B.2 local geometry refinement',[[924,931]],'Rooted:Layers rooted_girth Levels:next_level Layers.lines Order:LocalOrder order_counts order_data fieldSize Geometry Geometry.ree','family supplies local geometry, exact counts and girth derived'),
('B.1 and 2.1 exact-order refinement',[[397,399],[888,895]],'Padding:pad pad_dist pad_eft Witness quartic pickScale size_bracket ExactOrder:atScale exact_order OctagonFamily:exact_lower','both unconditional, exact_lower uses proved field spacing beyond B.2')])
rows.extend([
('B.2 auxiliary field',[[924,931]],'Twist:Binary binary_card Twist full_power frob twist twist_apply twist_inv fixed no_shift norm norm_zero','all odd binary extension degrees, including one'),
('B.2 auxiliary directions',[[924,931]],'Ovoid:difference reverse_norm secant ray unique_ray skew no_third Coordinates:Equations parameter decode pair_unique','local equations and projective ovoid, including exceptional direction'),
('B.2 auxiliary generator orbit',[[924,931]],'Panel:Reach flip short torus shift_norm scale_norm torus_ray flip_ray sound Transitive:dilation translate every_ray orbit_eq','exact orbit on four coordinates, independent of global incidence'),
('B.2 auxiliary cone',[[924,931]],'Cone:Direction ConePoint vec unique_vec On complete_line cone Twist.incident direction_count cone_count Chamber:Chart standard Chart.apex_degree Chart.generator_degree','local incidence and degrees at the apex and its generators'),
('B.2 auxiliary orbit reduction',[[924,931]],'Chamber:Move.transport extend Orbit:flags act flags_order axes Candidate model Compatible from_orbits','conditional on embedding with closure and one global grading per field')])
rows.extend([
('B.2 auxiliary orbit coverage',[[924,931]],'Apartment:oddSide ProductOf Apartment Covered neighbors next cover descend Galleries:grading gradingAt girth certified','nine representative vertices and two stabilizer identities imply global Layers'),
('B.2 auxiliary matrix filtration',[[924,931]],'Bands:mirror entries row wt root_table mirror_table path_table Transport:Tracks Sparse reflTrack Positive positiveTrack Height:height height_move base_height','explicit Wilson support tables and conditional transport of the coordinate levels'),
('B.2 auxiliary global grading',[[924,931]],'Filtration:Data word track rank apartment girth compatible geometry','no labeling hypothesis, requires the two stabilizer factorizations and action data'),
('B.2 auxiliary lifts',[[924,931]],'Lifts:Lifts progress point translate pencil factor data from_lifts','closed chart with specified generator lifts gives geometry, optional route')])
rows.extend([
('B.2 auxiliary symbolic substitutions',[[924,931]],'Parity:mask readBits expand same Cubic:pack pull move term pull_term pull_row WilsonOps:weights degree rho sigma long short Packet agrees test Relations:book Seal:Verified verified','four actual matrices, formal twisted cubics, 1001 equations checked with kernel reduction'),
('B.2 auxiliary invariant',[[924,931]],'Torus:diagonal char_twist diag_row Relations Relations.torus Relations.applyOp Words:Generator act word inverse_table act_injective separate seed preserve','diagonal characters and word induction over characteristic two'),
('B.2 auxiliary apex return',[[924,931]],'Extract:bounded elimination residual six_support five_support Direction:coordinates nontrivial_block equations Returns conclude Stabilizer:return_word ambient realization apex stabilizer','arbitrary finite words, all elements of the generated finite-field subgroup'),
('B.2 auxiliary closed pencil',[[924,931]],'Pencil:pencil plane_eq no_extra Apex:rotate shear dilate lift all_planes closed binary_closed Star:distinct graph right_regular binary_regular','exact neighborhood in full flag orbit and degree q²+1'),
('B.2 auxiliary factorization',[[924,931]],'Actions:support_table short_sparse long_sparse diag_sparse mirror_sparse square fixed generators RightPanel:translate_plane every_plane right_factor LeftPanel:point_inj normalized classify produce left_factor','both image factorizations and sparse matrix hypotheses'),
('B.2 auxiliary uniform family',[[924,931]],'OctagonFamily:actionData left_regular octagon family ree_tits Unconditional:to_window','all odd binary extension degrees, corrected point-count theorem without a geometry premise')])
rows.append(('B.1 and 2.1 budget limits',[[397,399],[888,895]],'Sharp:Achieves sizeFactor small_order all_orders saturated capacity compare_min transfer uncapped_dense dense_limit linear_limit','uniform exact orders N≥2, f≥1, N≤(Cf)^11, independent caps and converses'))
rows.extend([
('Technical overview greedy decision',[[279,285],[410,425]],'Overview:overviewTest prefix_bound overview_iff same_scan threeCycle triangle_survives','same scan for a common order refining weights, including ties and faults at the candidate'),
('Structural extremum',[[329,333],[369,383]],'Structural:High Realized gamma attained maximal high_iff','attained maximum over actual finite simple graphs of girth greater than 2k'),
('Structural EFT implication',[[329,333],[384,402]],'Structural:Hypothesis Hard hard_seven choose cancel_scale absorb Extremal implication seven','odd k conditional on uniform upper and hard inputs on a square-budget slice, k=7 needs only the hypothetical upper'),
('Structural Moore substitution',[[384,396]],'Structural:rounded via_moore','conditional arithmetic with the Moore estimate and structural estimate supplied'),
('Structural VFT aside',[[58,63],[380,383]],'VertexAside:surviving VFT VertexUpper VertexHard vertex_implication','conditional on the cited upper estimate and a hypothetical lower with adequate coverage at integral quotients ≥2')])
rows.extend([
('Section 4.1 two-role pruning',[[487,498]],'AuthorPrune:load prune_both','remove all initially heavy edges, retain at least half'),
('Section 4.1 projected cycles',[[499,506]],'SplitCycle:Projects Projects.link Projects.walk Simple.trail Projects.subcycle Projects.strong','the same maximum has a witness on a simple subcycle of the projected trail'),
('Section 4.1 equitable splits',[[499,506]],'Bisect:starAt deg handshake halfEnd back bisect bisect_project new_stars Splits Splits.projects NormalizeDegree:largeStars large_limit increases terminate degree_normalization','fixed initial average d at least one, n to 2n vertices and maximum below eight times the final average'),
('Lemma 4.4 direct expectation',[[542,613]],'Rate:drawn color_fibers total_drawn DirectMean:sampled pairsKept cleaned delete_charge remaining remaining_iff census_le alpha_bound three_mean two_mean AuthorCount:lemma44_direct direct_combine AuthorSides:sampled_strong','exact p=8k/d, cleaned edge and path means at least 3nk and 2nk'),
('Theorems 4.1, 1.4, 1.6 via splitting',[[187,200],[243,256],[457,473],[749,827]],'AuthorRoute:split_arithmetic theorem41_split both_split Exponents:Printed','both scans, unchanged stretch and faults, direct expectation and the polynomial list implementation'),
('B.2 and B.3 equivalence',[[900,903],[924,946]],'AuthorSides:polygon_iff','exclusion of corrected polygons of sizes 2 to 7 iff incidence girth at least 16'),
('B.1 two-sided raw size estimates',[[948,1010]],'AuthorSides:copied_side copied_counts','both copied sides and edge counts in both original and final parameters')])
index=[]
for label,ranges,names,scope in rows:
    refs=[]
    for word in names.split():
        if ':' in word: mod,word=word.split(':')
        path=Path('PartialEFT')/(mod+'.lean')
        text=(root/path).read_text()
        hits=[i for i,s in enumerate(text.splitlines(),1) if re.match(r'^(?:noncomputable )?(?:def|theorem|structure|abbrev|inductive) '+re.escape(word)+r'(?= |$)',s)]
        assert len(hits)==1,(path,word)
        refs.append(dict(file=str(path),line=hits[0],name=word))
    index.append(dict(claim=label,reader_ranges=ranges,scope=scope,locations=refs))
print(json.dumps(dict(reader_sha256=json.loads((root/'source.json').read_text())['sha256'],entries=index),indent=2,ensure_ascii=False))
