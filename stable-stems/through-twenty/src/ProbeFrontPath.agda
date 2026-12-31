{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeFrontPath where

-- Factor the comparison path into a variable path through the
-- four lower entries and an endpoint with a unique component.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
import Cubical.HITs.PropositionalTruncation as T

private module ProbeFrontFinish where
  -- Stop after matching the entries in degrees 51, 52, 53 and 59.
  -- The residual now contains the seventh entry as well.

  open import Cubical.Homotopy.Loopspace using (Ω)
  open import MarkedHighNull using (B; module Mark)
  open import MarkedSecondLayer using (L; O; H)
  open import MarkedAdjointBoundary using (Σ₊)
  open import ProbeTopMismatch using (A; up; join)
  import ProbeLineEndpoint
  import ProbeBoundaryResidual
  import MarkedHighNull

  module Given {X F : Pointed₀} (q : X →∙ F) (v : Σ₊ (Σ₊ B) →∙ F)
    (z : fiber∙ q →∙ L) (o : fiber∙ z →∙ O) (c : isConnected 4 (typ (fiber∙ z))) where
    module N = MarkedHighNull.Given q v z o using (module At; letter; line)
    private module D = ProbeBoundaryResidual.Given z o (isConnectedSubtr 3 1 c) using (module At)

    module Initial = ProbeLineEndpoint.Given q v z o c using (Matching; Coherence; possible; same)
    open Initial public
    private
      module E (a : Matching) = N.At (fst a) (snd a) using (module A; module Upper; triangle)
      module Q (a : Matching) = D.At Mark.Cofiber Mark.cone-connected (E.A.extension a) using (translate)

    β : A →∙ fiber∙ o
    β = N.letter ∘∙ up

    module At {W : Pointed₀} (r : W →∙ A) (l : W →∙ B) where
      pipe : (B →∙ Ω H) → W →∙ fiber∙ o
      pipe u = N.letter ∘∙ join (up ∘∙ r) (u ∘∙ l)

      abstract
        finish : (a : Matching) → Coherence a → pipe N.line ≡ β ∘∙ r
        finish a s = cong (N.letter ∘∙_)
          (cong (join (up ∘∙ r)) (cong (_∘∙ l) (sym (E.triangle a))
            ∙ ∘∙-assoc (E.Upper.upper a) Mark.quotient l))
          ∙ Q.translate a r (Mark.quotient ∘∙ l) s

        unique : (a b : Matching) (s : Coherence a) (t : Coherence b) →
          T.∥ a ≡ b ∥₁ → T.∥ finish a s ≡ finish b t ∥₁
        unique a b s t e = T.map (cong (λ m → finish (fst m) (snd m))) (same a b s t e)

open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import StableTower using (T₁₂; x₃)
open import ProbeWideMark using (W; to-U)
open import ProbeTopMismatch using (A)
open import ProbeFrontCore using (L; high)
open import ProbeFrontInput using (s; module Frame)
open import ProbeWideTail using (line)

import MarkedDoubleLoopFamily as Family
import MarkedDoubleComparison
import MarkedLowStage
import StableTimeline

module Over (t : T₁₂) where
  open StableTimeline.Over t using (t₃; X₂; X₃; o₃; module B₀; module B₁; module B₂; module D₀)
  module M = MarkedDoubleComparison.Over t using (Match; Chosen; obtain; same; module N)
  open M public using (Match; Chosen; obtain)
  module Low = MarkedLowStage.Over X₃ o₃ using (low)
  private
    c₃ : isConnected 4 (typ X₃)
    c₃ = isConnectedSubtr 4 40 (fst (fst (snd (snd (x₃ t₃)))))

    module D = ProbeFrontFinish.Given B₁.S.q Family.v B₂.S.q Low.low c₃
      using (module At; module N; Coherence; Matching; possible; β)
    module N = M.N using (Marked; exists; module J)

    marked : N.Marked → D.Matching
    marked a = fst a , fst (snd a)

    abstract
      same : (a b : N.Marked) → T.∥ marked a ≡ marked b ∥₁
      same (v , e , p) (w , f , q) = N.J.same (v , e) (w , f)
        (isInjective→isMono (B₀.proj 48) (D₀.vacant 48 tt) {x = ∣ v ∣₂} {y = ∣ w ∣₂}
          (cong ∣_∣₂ (p ∙ sym q)))

  module F = Frame D.N.line using (Target; path; route; tail)
  open D public using (β)
  open F public using (tail)
  key : L →∙ fiber∙ Low.low
  key = D.N.letter ∘∙ high
  k = key ∘∙ s
  Data = Σ[ a ∈ N.Marked ] D.Coherence (marked a)
  Suffix = (w : typ W) → fst key (F.Target w) ≡ fst β (fst tail w)
  private module R = D.At tail line using (finish; unique)

  abstract
    base : (a : typ A) → fst B₂.S.projection (fst (fst β a)) ≡ pt X₂
    base a = refl

    exists : T.∥ Data ∥₁
    exists = T.rec T.squash₁ (λ a → T.map (a ,_) (D.possible (marked a))) N.exists

    suffix : Data → Suffix
    suffix a w = cong (fst D.N.letter) (F.path w)
      ∙ cong (λ j → fst j w) (R.finish (marked (fst a)) (snd a))

    fixed : (a b : Data) → T.∥ suffix a ≡ suffix b ∥₁
    fixed a b = T.map (λ h i w → cong (fst D.N.letter) (F.path w) ∙ cong (λ j → fst j w) (h i))
      (R.unique (marked (fst a)) (marked (fst b)) (snd a) (snd b) (same (fst a) (fst b)))

  Comparison = (w : typ W) → fst k (fst to-U w) ≡ fst β (fst tail w)
  path : Match → Data → Comparison
  path p a w = cong (fst key) (F.route p w) ∙ suffix a w
