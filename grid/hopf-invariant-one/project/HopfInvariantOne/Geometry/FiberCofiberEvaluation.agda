{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.FiberCofiberEvaluation where

-- Audit §0.1, with the actual stored fiber nullhomotopy: the relative
-- fiber representative maps to a loop in the actual cofiber, and the
-- actual cofiber evaluation sends that loop to the canonical ΩP value.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base using (cofib∙; inr; push)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import HopfInvariantOne.Geometry.FiberSequence
open import HopfInvariantOne.Geometry.CofiberCounit using (cofiber-extension∙)

private
  variable
    ℓ : Level

module Evaluation {X P : Pointed ℓ} (q : X →∙ P) where

  private
    module F = FiberSequence q

  fiber-inclusion : fiber∙ q →∙ X
  fiber-inclusion = F.inclusion

  layer : Pointed ℓ
  layer = cofib∙ (fiber-inclusion .fst)

  evaluation : layer →∙ P
  evaluation = cofiber-extension∙ (fiber-inclusion .fst)
    (pt P) (q .fst) (λ a → sym (a .snd))

  -- The chosen path closes the loop at the actual cone apex.  Its last
  -- side is the inverse glue of the actual fiber basepoint (pt X,q.snd).
  relative-loop : fiber∙ fiber-inclusion →∙ Ω layer
  relative-loop .fst (a , p) = (push a ∙ cong inr p) ∙ sym (push (pt (fiber∙ q)))
  relative-loop .snd =
    cong (_∙ sym (push (pt (fiber∙ q))))
      (sym (rUnit (push (pt (fiber∙ q)))))
    ∙ rCancel (push (pt (fiber∙ q)))

  evaluation-on-representative : (z : typ (fiber∙ fiber-inclusion))
    → Ω→ evaluation .fst (relative-loop .fst z) ≡ F.canonical-map z
  evaluation-on-representative ((x , null) , p) =
    sym (rUnit (cong (evaluation .fst) (relative-loop .fst ((x , null) , p))))
    ∙ cong-∙ (evaluation .fst)
        (push (x , null) ∙ cong inr p) (sym (push (pt (fiber∙ q))))
    ∙ cong (_∙ q .snd) (cong-∙ (evaluation .fst) (push (x , null)) (cong inr p))
    ∙ sym (assoc (sym null) (cong (q .fst) p) (q .snd))

  -- Full equality of pointed maps.  The untruncated computation above
  -- records the precise representative and nullhomotopy orientation.
  evaluation-square : Ω→ evaluation ∘∙ relative-loop
    ≡ ≃∙map F.canonical-fiber-equivalence
  evaluation-square = →∙Homogeneous≡ (isHomogeneousPath _ _)
    (funExt evaluation-on-representative)

  -- Thus the composite is an actual equivalence before any truncation or
  -- stable-range claim.  Connectivity of the first factor is a separate
  -- Blakers--Massey input and is not assumed or asserted by this theorem.
  composite-is-equivalence : isEquiv ((Ω→ evaluation ∘∙ relative-loop) .fst)
  composite-is-equivalence = subst isEquiv
    (sym (cong fst evaluation-square))
    (F.canonical-fiber-equivalence .fst .snd)

  composite-equivalence : fiber∙ fiber-inclusion ≃∙ Ω P
  composite-equivalence .fst = (Ω→ evaluation ∘∙ relative-loop) .fst
    , composite-is-equivalence
  composite-equivalence .snd = (Ω→ evaluation ∘∙ relative-loop) .snd
