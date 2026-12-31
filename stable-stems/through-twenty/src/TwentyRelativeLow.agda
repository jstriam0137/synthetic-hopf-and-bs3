{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyRelativeLow where

-- The two lower syzygies vanish outright.  The third one lies in
-- the span of Sq¹m, so a single restriction suffices to kill it.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool; false; true; _and_)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤-+ˡ)
open import Cubical.Data.List using (_∷_; [])
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import SteenrodChains using (Key; Chain; all; good; isEmpty; parity; apply; column; check; weight)
open import SteenrodBasisCoverage using (True; Basic; covers; holds)
open import AdamsStage using (Spots; module State)
open import AdamsTerms using (H; module At)
open import StableProfiles using (P2; P3; R3; R5)
open import TwentyRelativeDomain
open import TwentyRelativeEvaluation using (module L; module J; module With; module Pull)
open import TwentyRelativeCertificate using (module Fixed)
import TwentyRelativeStage as Stage
import TwentyRelativeRestriction as Base
import AdamsContraction as Chain'
import ColumnCoverage
import BinarySubspace as Sub
open IsGroupHom

private
  literal : Key → Chain
  literal k = k ∷ []

  test-low : Bool → Key → Bool
  test-low l t = all (good P (weight P3 t)) (literal t) and
    isEmpty (parity (t ∷ apply (column (Fixed.row l)) (literal t)))

  agrees : (l : Bool) → check P3 15 (test-low l) ≡ true
  agrees true = refl
  agrees false = refl

  tests : (l : Bool) (n : ℕ) → n ≤ 15 → (t : Key) → Basic P3 n t →
    True (all (good P n) (literal t) and isEmpty (parity (t ∷ apply (column (Fixed.row l)) (literal t))))
  tests l n e t h = subst (λ u → True (all (good P u) (literal t) and
    isEmpty (parity (t ∷ apply (column (Fixed.row l)) (literal t)))))
    (snd (fst h)) (covers P3 15 (test-low l) (holds (agrees l)) n e t h)

module Over (l : Bool) (X : Pointed₀) (o : Spots P3 42 X)
  (ready : State.Ready P3 42 X o 32)
  (presented : State.From.Presented P3 42 X o P2 R3 32) where
  module A = Stage.At l X o ready presented using (δ; Choice; boundary; Realization; exists; comparison)
  module C = On l X o
  module B = Base.Over l X o ready presented using (module Middle; module Second; middle; second)
  module U = With l using (module Sub; ψ)
  module S = Fixed l
  module M = Stage.M
  module Read = Stage.At.D l X o ready presented using (read)
  module Origin = Stage.At.A l X o ready presented using (read)
  module Small (n : ℕ) (e : n ≤ 15) (e₁ : n ≤ 32) (e₂ : 43 + n ≤ 62) (e₃ : 3 + (42 + n) ≤ 86) where
    private module Basis = J.AtDegree.InRange n e₃ using (generate)
    module Span = ColumnCoverage.At.Section (L.strand n) (J.strand n) S.row (U.Sub.map n)
      (Pull.realizes l n) literal (tests l n e) using (onto)

    abstract
      sur : isSurjective (Read.read n)
      sur x = T.rec T.squash₁ (λ { (v , t) → T.map (λ { (w , h) →
        w , isInjective→isMono (coHomHom∙ {G = ℤ/2} (43 + n) C.j) (C.A.low (43 + n) e₂)
        {x = fst (Read.read n) w} {y = x} (A.comparison n w ∙ cong (fst (Origin.read n)) h ∙ t) })
        (Span.onto Basis.generate v) }) (fst (snd (snd ready)) n e₁ (coHomFun∙ (43 + n) C.j x))

  module Given (v : A.Realization) where
    module O = Stage.At.Given.O l X o ready presented v using (read)
    module Law = Stage.At.Given.Law l X o ready presented v using (realizes)
    module Action = Stage.At.Given.Action l X o ready presented v using (map)
    module D₁ = Stage.At.W.R l X o ready presented 56 (≤-trans (≤-+ˡ {k = 1} (≤-+ˡ {k = 42} (8 , refl))) (19 , refl))
      using (mono)
    module D₂ = Stage.At.W.R l X o ready presented 58 (≤-trans (≤-+ˡ {k = 1} (≤-+ˡ {k = 42} (6 , refl))) (19 , refl))
      using (mono)
    private
      module D₃ = Stage.At.W.R l X o ready presented 61 (≤-trans (≤-+ˡ {k = 1} (≤-+ˡ {k = 42} (3 , refl))) (19 , refl))
        using (module D; module High; boundary; δ)
      module D₅ = Stage.At.W.R l X o ready presented 62 (≤-trans (≤-+ˡ {k = 1} (≤-+ˡ {k = 42} (2 , refl))) (19 , refl))
        using (module D; module High; boundary; δ)

    a₁ : fst (H C.next 56)
    a₁ = fst (O.read 14) (M.expression 14 (R5 1))
    a₂ : fst (H C.next 58)
    a₂ = fst (O.read 16) (M.expression 16 (R5 2))
    a₃ : fst (H C.next 61)
    a₃ = fst (O.read 19) (M.expression 19 (R5 3))
    a₅ : fst (H C.next 62)
    a₅ = fst (O.read 20) (M.expression 20 (R5 5))

    abstract
      first : a₁ ≡ 0ₕ∙ 56
      first = D₁.mono (Small.sur 13 (2 , refl) (19 , refl) (6 , refl) (28 , refl)) _
        (Chain'.Maps.cycle (M.strand 14) (L.strand 14) R (Action.map 14 (8 , refl))
          (Law.realizes 14 (8 , refl)) (R5 1) tt tt)

      second : a₂ ≡ 0ₕ∙ 58
      second = D₂.mono (Small.sur 15 (0 , refl) (17 , refl) (4 , refl) (26 , refl)) _
        (Chain'.Maps.cycle (M.strand 16) (L.strand 16) R (Action.map 16 (6 , refl))
          (Law.realizes 16 (6 , refl)) (R5 2) tt tt)

      third : (E : Sub.Subspace (H C.next 61)) → Sub.has E B.Middle.point → Sub.has E a₃
      third E hit = T.rec (Sub.prop E a₃)
        (λ { (x , e) → subst (Sub.has E) e (B.middle E hit x) })
        (D₃.D.kernel-connecting-image-restriction a₃
          (sym (D₃.boundary a₃) ∙ cong D₃.High.pull van ∙ pres1 (snd D₃.High.iso)))
        where
        van : isInKer D₃.δ a₃
        van = Chain'.Maps.cycle (M.strand 19) (L.strand 19) R (Action.map 19 (3 , refl))
          (Law.realizes 19 (3 , refl)) (R5 3) tt tt

      fifth : (E : Sub.Subspace (H C.next 62)) → Sub.has E B.Second.point → Sub.has E a₅
      fifth E hit = T.rec (Sub.prop E a₅)
        (λ { (x , e) → subst (Sub.has E) e (B.second E hit x) })
        (D₅.D.kernel-connecting-image-restriction a₅
          (sym (D₅.boundary a₅) ∙ cong D₅.High.pull van ∙ pres1 (snd D₅.High.iso)))
        where
        van : isInKer D₅.δ a₅
        van = Chain'.Maps.cycle (M.strand 20) (L.strand 20) R (Action.map 20 (2 , refl))
          (Law.realizes 20 (2 , refl)) (R5 5) tt tt
