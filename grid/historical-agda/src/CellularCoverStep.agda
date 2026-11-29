{-# OPTIONS --cubical --safe #-}

-- One dimension-independent cellular cover step. This uses the official
-- Cubical v0.5 3x3 theorem, with its selected homotopies and fillers.
--
-- Unlike shared-skeleton gluing, the three base types may be different.
-- The actual attaching-map commutations are input as WHOLE functions of
-- (cell index, boundary point); their path terms are retained below.
module CellularCoverStep where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (_×_; _,_; fst; snd)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push)
open import Cubical.HITs.Pushout.Properties using (3x3-span)

module CoverStep
  (AL A0 AR SL S0 SR B D : Type₀)
  (baseL : A0 → AL) (baseR : A0 → AR)
  (indexL : S0 → SL) (indexR : S0 → SR)
  (inc : B → D)
  (αL : SL → B → AL) (α0 : S0 → B → A0) (αR : SR → B → AR)
  (hL : (s : S0) (b : B) → αL (indexL s) b ≡ baseL (α0 s b))
  (hR : (s : S0) (b : B) → αR (indexR s) b ≡ baseR (α0 s b))
  where

  -- All twelve maps of the diagram are explicit indexed cellular maps.
  boundaryL : S0 × B → SL × B
  boundaryL (s , b) = indexL s , b
  boundaryR : S0 × B → SR × B
  boundaryR (s , b) = indexR s , b

  diskL : S0 × D → SL × D
  diskL (s , d) = indexL s , d
  diskR : S0 × D → SR × D
  diskR (s , d) = indexR s , d

  attachL : SL × B → AL
  attachL (s , b) = αL s b
  attach0 : S0 × B → A0
  attach0 (s , b) = α0 s b
  attachR : SR × B → AR
  attachR (s , b) = αR s b

  includeL : SL × B → SL × D
  includeL (s , b) = s , inc b
  include0 : S0 × B → S0 × D
  include0 (s , b) = s , inc b
  includeR : SR × B → SR × D
  includeR (s , b) = s , inc b

  cellular-diagram : 3x3-span
  3x3-span.A00 cellular-diagram = AL
  3x3-span.A02 cellular-diagram = SL × B
  3x3-span.A04 cellular-diagram = SL × D
  3x3-span.A20 cellular-diagram = A0
  3x3-span.A22 cellular-diagram = S0 × B
  3x3-span.A24 cellular-diagram = S0 × D
  3x3-span.A40 cellular-diagram = AR
  3x3-span.A42 cellular-diagram = SR × B
  3x3-span.A44 cellular-diagram = SR × D
  3x3-span.f10 cellular-diagram = baseL
  3x3-span.f12 cellular-diagram = boundaryL
  3x3-span.f14 cellular-diagram = diskL
  3x3-span.f30 cellular-diagram = baseR
  3x3-span.f32 cellular-diagram = boundaryR
  3x3-span.f34 cellular-diagram = diskR
  3x3-span.f01 cellular-diagram = attachL
  3x3-span.f21 cellular-diagram = attach0
  3x3-span.f41 cellular-diagram = attachR
  3x3-span.f03 cellular-diagram = includeL
  3x3-span.f23 cellular-diagram = include0
  3x3-span.f43 cellular-diagram = includeR
  3x3-span.H11 cellular-diagram (s , b) = hL s b
  3x3-span.H13 cellular-diagram (s , b) = refl
  3x3-span.H31 cellular-diagram (s , b) = hR s b
  3x3-span.H33 cellular-diagram (s , b) = refl

  private
    module T = 3x3-span cellular-diagram

  -- Three genuine cellular attachments, with the original selected maps.
  LeftAttachment : Type₀
  LeftAttachment = Pushout attachL includeL
  MiddleAttachment : Type₀
  MiddleAttachment = Pushout attach0 include0
  RightAttachment : Type₀
  RightAttachment = Pushout attachR includeR

  attachment-left : MiddleAttachment → LeftAttachment
  attachment-left = T.f1□
  attachment-right : MiddleAttachment → RightAttachment
  attachment-right = T.f3□

  AttachmentCover : Type₀
  AttachmentCover = Pushout attachment-left attachment-right

  -- The other order first glues the base, the indexed boundaries, and
  -- the indexed disks. No graph-cover equivalence is silently assumed.
  BaseCover : Type₀
  BaseCover = Pushout baseL baseR
  BoundaryCover : Type₀
  BoundaryCover = Pushout boundaryL boundaryR
  DiskCover : Type₀
  DiskCover = Pushout diskL diskR

  cover-attaching : BoundaryCover → BaseCover
  cover-attaching = T.f□1
  cover-inclusion : BoundaryCover → DiskCover
  cover-inclusion = T.f□3

  SingleAttachment : Type₀
  SingleAttachment = Pushout cover-attaching cover-inclusion

  -- Orientation: pushout of attachments → attachment of the vertical
  -- pushouts. Both inverse homotopies are the actual selected3x3 fillers.
  cellular-cover-step : Iso AttachmentCover SingleAttachment
  Iso.fun cellular-cover-step = Iso.inv T.3x3-Iso
  Iso.inv cellular-cover-step = Iso.fun T.3x3-Iso
  Iso.sec cellular-cover-step = Iso.ret T.3x3-Iso
  Iso.ret cellular-cover-step = Iso.sec T.3x3-Iso

  -- Exact boundary formulas. The two attaching homotopies are retained
  -- with their prescribed orientations. The reflexive disk corrections
  -- are displayed rather than silently replacing a pasted path by push.
  attachment-left-boundary : (s : S0) (b : B) →
    cong attachment-left (push (s , b)) ≡
      ((λ j → inl (hL s b (~ j))) ∙∙ push (indexL s , b) ∙∙ refl)
  attachment-left-boundary s b = refl

  attachment-right-boundary : (s : S0) (b : B) →
    cong attachment-right (push (s , b)) ≡
      ((λ j → inl (hR s b (~ j))) ∙∙ push (indexR s , b) ∙∙ refl)
  attachment-right-boundary s b = refl

  cover-attaching-boundary : (s : S0) (b : B) →
    cong cover-attaching (push (s , b)) ≡
      ((λ j → inl (hL s b j)) ∙∙ push (α0 s b)
        ∙∙ (λ j → inr (hR s b (~ j))))
  cover-attaching-boundary s b = refl

  cover-inclusion-boundary : (s : S0) (b : B) →
    cong cover-inclusion (push (s , b)) ≡
      (refl ∙∙ push (s , inc b) ∙∙ refl)
  cover-inclusion-boundary s b = refl

  -- A boundary edge moves the ENTIRE attaching path, including hL and hR.
  -- Thus a Boundary2 specialization retains all four of its edge clauses.
  cover-attaching-edge : (s : S0) {b0 b1 : B} (p : b0 ≡ b1) →
    PathP (λ i → inl (αL (indexL s) (p i)) ≡
                   inr (αR (indexR s) (p i)))
      (cong cover-attaching (push (s , b0)))
      (cong cover-attaching (push (s , b1)))
  cover-attaching-edge s p i j = cover-attaching (push (s , p i) j)

  -- Read the selected equivalence on base and disk overlaps and on their
  -- mixed attaching square. The mixed term is the library's complete
  -- filler with this particular indexed diagram, not an unspecified cell.
  step-base-overlap : (a : A0) →
    cong (Iso.fun cellular-cover-step) (push (inl a)) ≡
      (λ i → inl (push a i))
  step-base-overlap a = refl

  step-disk-overlap : (s : S0) (d : D) →
    cong (Iso.fun cellular-cover-step) (push (inr (s , d))) ≡
      (λ i → inr (push (s , d) i))
  step-disk-overlap s d = refl

  step-mixed-attaching : (s : S0) (b : B) (i j : I) →
    Iso.fun cellular-cover-step (push (push (s , b) i) j) ≡
      T.backward-filler (s , b) i j i1
  step-mixed-attaching s b i j = refl

  -- Both directions retain exactly the chosen record, including the
  -- whole input hL/hR families. No hprop argument is used on cell fillers.
  step-section : (x : SingleAttachment) →
    Iso.fun cellular-cover-step (Iso.inv cellular-cover-step x) ≡ x
  step-section = Iso.sec cellular-cover-step

  step-retraction : (x : AttachmentCover) →
    Iso.inv cellular-cover-step (Iso.fun cellular-cover-step x) ≡ x
  step-retraction = Iso.ret cellular-cover-step
