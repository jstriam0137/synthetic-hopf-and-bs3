{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixBinaryColumns where

-- With coefficients killed by two, the first two higher columns
-- are isomorphisms since their integral multipliers are both three.

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function using (_∘_)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.ZCohomology.Base using (coHomK-ptd)
open import DividedCoordinates using (cup)

private module JamesTwentyFour where
  -- The pure column in degree 24. The mixed summand vanishes because
  -- H¹⁸(ΩS¹³; A) = 0. Changing coefficients sends the multiplier 3 to 1.
  open import Cubical.Foundations.Prelude hiding (lower)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (GroupHom)
  open import Cubical.Algebra.Group.ZAction using (homPresℤ·; _ℤ[_]·_)
  open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
  open import Cubical.ZCohomology.GroupStructure using (coHomGr)
  import Cubical.Cohomology.EilenbergMacLane.Base as H
  open import WordClasses using (module First; module Step)
  open import CohomologyCoordinates
  open import SevenRestriction using (U; V; encode; u; module Extend; module Target)
  import SevenRestriction as N
  import WordColumns
  open import JamesFourthSix using (fourth; second; module J; module W; module Q; commute₆; commute₁₂)
  import JamesFourthSix as C
  import SixLetterExtension as M
  import FiveColumns
  import ChangeCoefficients as Change
  module On (h : Ω (S₊∙ 7) →∙ Ω (S₊∙ 13))
    (p : S.∣ u ∘ fst h ∣₂ ≡ S.∣ J.quadratic ∘ fst encode ∣₂)
    (A : AbGroup ℓ-zero) (two : (x : fst A) →
      pos 2 ℤ[ AbGroup→Group A ]· x ≡ GroupStr.1g (snd (AbGroup→Group A))) where
    private
      module P = FiveColumns.Summands V (S₊∙ 6) A 24
      abstract
        lower : Coordinates 24 fourth (EM∙ A 24)
        lower = transport-coordinates encode 24 (W.power 3) (EM∙ A 24)
          (WordColumns.At.WithCoefficients.coordinates 2 commute₆ 2 A two 3)

        upper : Coordinates 24 second (EM∙ A 24)
        upper = transport-coordinates Target.encode 24 Q.quadratic (EM∙ A 24)
          (WordColumns.At.WithCoefficients.coordinates 8 commute₁₂ 2 A two 1)

      K = AbGroup→Group (H.coHomGr 24 A U)
      module B = GroupStr (snd K)
      X = coHomK-ptd 24 →∙ EM∙ A 24
      pure : X ≃ S.∥ (V → typ (S₊∙ 6) → EM A 24) ∥₂
      pure = compEquiv (realize 24 second (EM∙ A 24) , upper)
        (S.map P.include , P.pure (subst (λ Z → isContr S.∥ (V → typ Z) ∥₂)
          (sym (With.sphere A 6 18)) (N.On.away A 1 5 5 refl)))
      col = S.map (Extend.compare A 24 (fst h))

      abstract
        odd : (x : fst K) → pos 3 ℤ[ K ]· x ≡ x
        odd x = cong (x B.·_) (cong (x B.·_) (B.·IdR x) ∙ Change.On.ModTwo.double A 23 two U x)
          ∙ B.·IdR x

        formula : (f : X) → col (fst pure f) ≡ realize 24 fourth (EM∙ A 24) f
        formula f = cong S.∣_∣₂ (M.On.Constant.pure A 24 (fst h) (fst f ∘ second))
          ∙ cong (fst g) (C.On.formula h p)
          ∙ homPresℤ· g S.∣ fourth ∣₂ (pos 3) ∙ odd _
          where
          g : GroupHom (coHomGr 24 U) K
          g = Change.On.Map.induced A 23 f U

    abstract
      twenty-four : isEquiv col
      twenty-four = rCancelIsEquiv col (fst pure)
        (subst isEquiv (sym (funExt formula)) lower) (snd pure)

open import Cubical.Foundations.Prelude
open import Cubical.Functions.Embedding using (isEmbedding)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import CohomologyCoordinates using (Coordinates; realize; transport-coordinates; module With)
open import FiveColumns using (module Summands)
open import SevenRestriction using (U; V; encode; u; module Extend; module Domain)
import JamesWordClasses
open JamesWordClasses.At 4 using (linear; quadratic; cubic)
import SevenRestriction as R
import SixLetterTest as Test
import SixLetterProduct as Product
import SixLetterExtension as M
import TripleEM
import SevenColumns
import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import Cubical.ZCohomology.GroupStructure using (_+ₖ_)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_; _⌣ₖ_)
import WordClasses
import CoefficientShift as Shift
import OddJames as O
import SuspensionColumns as Columns

import ChangeCoefficients as Change
import Cubical.Cohomology.EilenbergMacLane.Base as H
open import Cubical.Algebra.AbGroup.Base using (AbGroup→Group)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Data.Int.Base using (pos)

module On (h : Ω (S₊∙ 7) →∙ Ω (S₊∙ 13))
  (p : S.∣ u ∘ fst h ∣₂ ≡ S.∣ quadratic ∘ fst encode ∣₂)
  (A : AbGroup ℓ-zero) (two : (x : fst A) →
    pos 2 ℤ[ AbGroup→Group A ]· x ≡ GroupStr.1g (snd (AbGroup→Group A))) where
  private
    module N = R.On A
    module E = M.On A
    module Q = Summands V (S₊∙ 6) A 18
    module T = TripleEM.On A
    K = AbGroup→Group (H.coHomGr 18 A U)
    module B = GroupStr (snd K)

    six : Coordinates 6 linear (EM∙ A 6)
    six = WordClasses.First.linear A 5 Test.connected linear (λ _ _ → refl)

    second : Coordinates 12 quadratic (EM∙ A 12)
    second = WordClasses.Step.raise A 5 4 linear quadratic (Shift.On.shift 6 4 A (cup 6 6))
      (Shift.On.shifts 6 4 A (cup 6 6)) (λ f w x → With.At.add A 11 f _ _) six

    abstract
      basis : Coordinates 18 (cubic ∘ fst encode) (EM∙ A 18)
      basis = transport-coordinates encode 18 cubic (EM∙ A 18)
        (WordClasses.Step.raise A 5 10 quadratic cubic (Shift.On.shift 6 10 A (cup 6 12))
          (Shift.On.shifts 6 10 A (cup 6 12)) (λ f w x → With.At.add A 17 f _ _) second)

    mixed : (coHomK-ptd 18 →∙ EM∙ A 18) ≃ S.∥ (V → S₊ 6 → EM A 18) ∥₂
    mixed = compEquiv (Shift.On.shift 6 10 A g , Shift.On.shifts 6 10 A g)
      (compEquiv (realize 12 u (S₊∙ 6 →∙ EM∙ A 18 ∙) ,
        subst (Coordinates 12 u) (sym (With.sphere A 6 12)) N.twelve)
        (S.map Q.forget , Q.mixed (N.away 1 5 5 refl)))
      where
      g = cup 6 12

    t : U → typ (coHomK-ptd 18)
    t = cubic ∘ fst encode
    times : S.∥ (U → EM A 18) ∥₂ → S.∥ (U → EM A 18) ∥₂
    times x = x B.· (x B.· x)
    product : S.∣ (λ w → linear (fst encode w) ⌣ₖ u (fst h w)) ∣₂
      ≡ S.∣ (λ w → t w +ₖ (t w +ₖ t w)) ∣₂
    product = cong (S.∣ linear ∘ fst encode ∣₂ ⌣_) p
      ∙ cong (S.map (_∘ fst encode)) Product.mixed

    module C = Columns.For.On (S₊∙ 6) V
      (isConnectedSubtr 3 10 (isConnectedPath 13 (sphereConnected 13) _ _)) (fst h) A
    module I = C.Initial 10 (isConnectedσ 5 {A = S₊∙ 6} (sphereConnected 6))
      (isConnectedSubtr 12 1 (isConnectedPath 13 (sphereConnected 13) _ _))
    module D = Domain.On A

    off : (n : ℕ) → isContr (N.H (6 + n)) → isContr (N.H n)
      → isContr (D.H (6 + n)) → isEquiv (C.column (6 + n))
    off n a b = C.vanishing (6 + n) a (subst (λ Z → isContr S.∥ (V → Z) ∥₂)
      (sym (O.On.sphere A 6 n)) b)

    abstract
      first : C.Below 11
      first = I.through , off 5 (N.away 0 10 0 refl) (N.away 0 4 6 refl) (D.away 1 4 0 refl)

      square : (f : coHomK-ptd 18 →∙ EM∙ A 18) →
        C.column 18 (fst mixed f) ≡ times (realize 18 t (EM∙ A 18) f)
      square f = cong S.∣_∣₂ (E.Product.mixed f (fst h) u)
        ∙ cong (S.map (fst f ∘_)) product
        ∙ cong S.∣_∣₂ (funExt λ x → With.At.add A 17 f (t x) (t x +ₖ t x)
          ∙ cong (Cubical.Homotopy.EilenbergMacLane.GroupStructure._+ₖ_ {G = A} {n = 18} (fst f (t x)))
            (With.At.add A 17 f (t x) (t x)))

      odd : (x : fst K) → times x ≡ x
      odd x = cong (x B.·_) (Change.On.ModTwo.double A 17 two U x)
        ∙ B.·IdR x

      formula : (f : coHomK-ptd 18 →∙ EM∙ A 18) →
        C.column 18 (fst mixed f) ≡ realize 18 t (EM∙ A 18) f
      formula f = square f ∙ odd (realize 18 t (EM∙ A 18) f)

      eighteen : isEquiv (C.column 18)
      eighteen = rCancelIsEquiv (C.column 18) (fst mixed)
        (subst isEquiv (sym (funExt formula)) basis) (snd mixed)

      below : C.Below 17
      below = ((((((first , SevenColumns.On.twelve h p A) ,
        off 7 (N.away 1 0 10 refl) (N.away 0 6 4 refl) (D.away 2 0 4 refl)) ,
        off 8 (N.away 1 1 9 refl) (N.away 0 7 3 refl) (D.away 2 1 3 refl)) ,
        off 9 (N.away 1 2 8 refl) (N.away 0 8 2 refl) (D.away 2 2 2 refl)) ,
        off 10 (N.away 1 3 7 refl) (N.away 0 9 1 refl) (D.away 2 3 1 refl)) ,
        off 11 (N.away 1 4 6 refl) (N.away 0 10 0 refl) (D.away 2 4 0 refl))

  abstract
    columns : C.Below 24
    columns = (((((((below , eighteen) ,
      off 13 (N.away 1 6 4 refl) (N.away 1 0 10 refl) (D.away 3 0 4 refl)) ,
      off 14 (N.away 1 7 3 refl) (N.away 1 1 9 refl) (D.away 3 1 3 refl)) ,
      off 15 (N.away 1 8 2 refl) (N.away 1 2 8 refl) (D.away 3 2 2 refl)) ,
      off 16 (N.away 1 9 1 refl) (N.away 1 3 7 refl) (D.away 3 3 1 refl)) ,
      off 17 (N.away 1 10 0 refl) (N.away 1 4 6 refl) (D.away 3 4 0 refl)) ,
      JamesTwentyFour.On.twenty-four h p A two)

    embedding : isEmbedding (Extend.compare A 24 (fst h))
    embedding = C.embedding 24 columns
