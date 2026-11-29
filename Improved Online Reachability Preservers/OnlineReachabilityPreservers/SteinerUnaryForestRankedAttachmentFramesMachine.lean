import OnlineReachabilityPreservers.SteinerUnaryForestPriceFramesMachine
import OnlineReachabilityPreservers.SteinerUnaryForestRankedAttachmentMachine

/-! Reuse shared native framing for all ordered candidates at one request terminal. -/

namespace OnlineReachabilityPreservers

open Turing

/-- A single request terminal, side and forest height shared by all candidate pairs. -/
structure SteinerForestAttachmentBatchInput where
  vertices : ℕ
  height : ℕ
  outward : Bool
  terminal : Fin vertices

private def attachmentFramesDimensions (height vertices : ℕ) : List SteinerForestArcHeaderSymbol :=
  (encodeSteinerUnaryForestVertexInput height vertices 0).map Sum.inr

private def attachmentFramesFirst (input : SteinerForestAttachmentBatchInput) : List SteinerForestArcHeaderSymbol :=
  encodeSteinerUnaryForestAttachmentRequest input.outward input.height input.terminal.val++
    Sum.inl ()::attachmentFramesDimensions input.height input.vertices

private def attachmentFramesSecond (input : SteinerForestAttachmentBatchInput) : List SteinerForestArcHeaderSymbol :=
  Sum.inl ()::attachmentFramesDimensions input.height input.vertices

/-- Supply the shared request prefix and both dimension prefixes once before all pair rows. -/
def steinerUnaryForestAttachmentBatchFrameInput (input : SteinerForestAttachmentBatchInput) : SteinerForestPriceFramesInput :=
  ((attachmentFramesFirst input).map embedSteinerUnaryForestRankSymbol,
    (attachmentFramesSecond input).map embedSteinerUnaryForestRankSymbol,
    (steinerAllArcQueries (steinerForestNetworkSize input.vertices input.height)).map steinerUnaryArcValues)

/-- Each candidate uses the original terminal and the same two canonical ranks as the price table. -/
def steinerForestAttachmentBatchRows (input : SteinerForestAttachmentBatchInput) : List SteinerForestRankedAttachmentInput :=
  (steinerAllArcQueries (steinerForestNetworkSize input.vertices input.height)).map fun arc =>
    ⟨input.vertices,input.height,input.outward,input.terminal,arc.1,arc.2⟩

/-- The prepared rank payload is the native ordered-pair enumeration without a change of order. -/
theorem encodeSteinerUnaryForestAttachmentBatchFrameInput_eq (input : SteinerForestAttachmentBatchInput) :
    let shared := steinerUnaryForestAttachmentBatchFrameInput input
    encodeSteinerUnaryForestPriceFrames shared = shared.1.map Sum.inr++Sum.inl ()::
      (shared.2.1.map Sum.inr++Sum.inl ()::
        (steinerUnaryForestPairEnumerationAnswer input.height input.vertices).map steinerForestPriceFramesRowSymbol) := rfl

private theorem attachmentFramesDimSplit (height vertices rank : ℕ) :
    (encodeSteinerUnaryForestVertexInput height vertices rank).map Sum.inr =
      attachmentFramesDimensions height vertices++
        List.replicate rank (Sum.inr (some true) : SteinerForestArcHeaderSymbol) := by
  have split : encodeSteinerUnaryForestVertexInput height vertices rank =
      encodeSteinerUnaryForestVertexInput height vertices 0++List.replicate rank (some true) := by
    change List.replicate vertices (some true)++some false::
      (List.replicate height (some true)++some false::List.replicate rank (some true)) =
      (List.replicate vertices (some true)++some false::(List.replicate height (some true)++[some false]))++
        List.replicate rank (some true)
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [split,List.map_append,List.map_replicate]
  rfl

private theorem attachmentFramesExactWord (input : SteinerForestAttachmentBatchInput)
    (left right : Fin (steinerForestNetworkSize input.vertices input.height)) :
    encodeSteinerUnaryForestRankedAttachment
      ⟨input.vertices,input.height,input.outward,input.terminal,left,right⟩ =
      attachmentFramesFirst input++List.replicate left.val (Sum.inr (some true))++
      attachmentFramesSecond input++List.replicate right.val (Sum.inr (some true)) := by
  let request := encodeSteinerUnaryForestAttachmentRequest input.outward input.height input.terminal.val
  change request++Sum.inl ()::((encodeSteinerUnaryForestVertexInput input.height input.vertices left.val).map Sum.inr++
      Sum.inl ()::(encodeSteinerUnaryForestVertexInput input.height input.vertices right.val).map Sum.inr) = _
  rw [attachmentFramesDimSplit,attachmentFramesDimSplit]
  simp only [attachmentFramesFirst,attachmentFramesSecond,request,List.append_assoc,List.cons_append]

/-- The shared native framer emits the exact original-rank attachment input at every pair. -/
theorem steinerUnaryForestAttachmentBatchFrames_exact (input : SteinerForestAttachmentBatchInput) :
    steinerUnaryForestPriceFramesAnswer (steinerUnaryForestAttachmentBatchFrameInput input) =
      (steinerForestAttachmentBatchRows input).flatMap fun row =>
        ((encodeSteinerUnaryForestRankedAttachment row).map embedSteinerUnaryForestRankSymbol).map Sum.inr++[Sum.inl ()] := by
  simp only [steinerUnaryForestPriceFramesAnswer,steinerUnaryForestAttachmentBatchFrameInput,steinerForestAttachmentBatchRows,
    List.flatMap_map]
  apply congrArg (List.flatMap · (steinerAllArcQueries (steinerForestNetworkSize input.vertices input.height)))
  funext arc
  rw [attachmentFramesExactWord]
  change ((attachmentFramesFirst input).map embedSteinerUnaryForestRankSymbol).map Sum.inr++
      List.replicate arc.1.val (steinerForestPriceFramesRowSymbol (some true))++
      ((attachmentFramesSecond input).map embedSteinerUnaryForestRankSymbol).map Sum.inr++
      List.replicate arc.2.val (steinerForestPriceFramesRowSymbol (some true))++[Sum.inl ()] = _
  simp only [List.map_append,List.map_replicate,List.append_assoc]
  rfl

/-- The native shared-prefix computation prepares every original-rank attachment packet in order. -/
def steinerUnaryForestAttachmentBatchFramesMachine_run (input : SteinerForestAttachmentBatchInput) :
    let raw := encodeSteinerUnaryForestPriceFrames (steinerUnaryForestAttachmentBatchFrameInput input)
    TM2OutputsInTime steinerUnaryForestPriceFramesMachine raw
      (some ((steinerForestAttachmentBatchRows input).flatMap fun row =>
        ((encodeSteinerUnaryForestRankedAttachment row).map embedSteinerUnaryForestRankSymbol).map Sum.inr++[Sum.inl ()]))
      (steinerUnaryForestPriceFramesTime raw.length) := by
  have run := steinerUnaryForestPriceFramesMachine_run (steinerUnaryForestAttachmentBatchFrameInput input)
  rw [steinerUnaryForestAttachmentBatchFrames_exact] at run
  exact run

/-- The shared request and dimension fields have the original attachment input separators. -/
theorem encodeSteinerUnaryForestAttachmentBatchFrameInput_fields (input : SteinerForestAttachmentBatchInput) :
    let request := (encodeSteinerUnaryForestAttachmentRequest input.outward input.height input.terminal.val).map
      (fun field => Sum.inr (embedSteinerUnaryForestRankSymbol field))
    let inner : SteinerForestPriceFramesSymbol := Sum.inr (embedSteinerUnaryForestRankSymbol (.inl ()))
    let dims := (encodeSteinerUnaryForestVertexInput input.height input.vertices 0).map steinerForestPriceFramesRowSymbol
    let ranks := (steinerUnaryForestPairEnumerationAnswer input.height input.vertices).map steinerForestPriceFramesRowSymbol
    encodeSteinerUnaryForestPriceFrames (steinerUnaryForestAttachmentBatchFrameInput input) =
      request++inner::(dims++Sum.inl ()::inner::(dims++Sum.inl ()::ranks)) := by
  rw [encodeSteinerUnaryForestAttachmentBatchFrameInput_eq]
  simp only [steinerUnaryForestAttachmentBatchFrameInput,attachmentFramesFirst,attachmentFramesSecond,attachmentFramesDimensions,
    List.map_append,List.map_cons,List.map_map,List.append_assoc,List.cons_append]
  rfl

end OnlineReachabilityPreservers
