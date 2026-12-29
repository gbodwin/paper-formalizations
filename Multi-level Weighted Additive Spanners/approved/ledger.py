from pathlib import Path
from figure import caption
def compose(main,review):
    header=main[:main.index('## Definitions')]
    header=header.replace('These changes preserve every numbered\nconclusion.', 'Figure 1 is schematic. Its verified comparison is 57 > 52.\nThese changes preserve every numbered conclusion.')
    header=header.replace('This is the current ledger.', '''**Historical experiments remain unreproduced.** The available inputs
and outcome records are incomplete. Lean guarantees the mathematical
results under the documented conventions. It does not verify the
historical solver runs, approximation ratios, timings or plots.

This is the current ledger.''')
    body=main[main.index('## Definitions'):main.index('## Figure 1 and Sections')]
    figure='''## Figure 1 · L322–327 · Approved schematic

![Figure 1, schematic edge accounting for two nested levels](Figure1.svg)

'''+''.join('> '+l+'\n' for l in caption.splitlines())+'''
**57 > 52.** Both panels use “Comparison solution” for the right-hand
choice. The drawing makes no assertion about an optimum. The caption
and labels supersede the v3 illustration in this private package.
The arXiv paper and any earlier public materials are unchanged.

The page 8 rendering has SHA-256
`84cddfe4f629c261164c955a2c25c36ed53af3d6ce4cab1850b58d3f6aa349eb`.
The drawing and caption in the source do not identify the complete
weighted input, allowance or terminals. No instance was reconstructed.
FigureOne.counts and FigureOne.figure check the edge accounting.
FigureOne.comparison proves a strict cost comparison conditional on
feasibility. No numbered theorem uses the figure.

### Scope of the original illustration

'''+review[review.index('The page shows'):review.index('### Author decision')].replace('### New obstruction proved in Lean','### Independent obstruction proved in Lean')
    runtime=main[main.index('### Runtime and logical scope'):main.index('### Source issues outside')]
    runtime=runtime[:runtime.index('* global_le_local')]
    index=review[review.index('## Other mathematical claims'):review.index('## Historical evidence')]
    index=index.replace('The evidence and\nexceptions below complement the unchanged integrated crosswalk.', 'This table distinguishes internal results, inherited assumptions, citations and empirical statements.')
    index=index.replace('The integrated crosswalk gives','The runtime analysis below gives')
    historical=review[review.index('## Historical evidence'):]
    additional=main[main.index('Static reading of the pinned'):main.index('### Runtime and logical scope')]
    issues=main[main.index('* Large manifests naming'):]
    return (header+body+figure+index+runtime+historical+'\n### Additional static checks of the archived code\n\n'+additional+issues).encode()
if __name__=='__main__':
    from gate import inputs
    main,review=inputs()
    d=compose(main,review)
    with Path('CROSSWALK.md').open('xb') as f:f.write(d)
