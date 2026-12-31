{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesTwentiethColumn where

-- The mixed comparison in degree twenty has coefficient 3 ⋅ 5.
-- The factors come from h*D₂ = 3D₄ and D₁D₄ = 5D₅.

open import Cubical.Foundations.Pointed
open import FiveRestriction using (U; V; module Extend)
open import StemSeven.LoopPower using (linear)

private module ExtensionProducts where
  -- Extend multiplication by a class of arbitrary positive degree.
  -- The target after currying has h-level six in every degree.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed.Homogeneous
  open import Cubical.Foundations.HLevels
  open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.Algebra.AbGroup.Base using (AbGroup)
  open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
  open import Cubical.HITs.Susp using (toSusp)
  import Cubical.HITs.Truncation as T
  open import Cubical.Homotopy.Connected using (module elim; isConnectedFunSubtr)
  open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM; 0ₖ)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM; isOfHLevel→∙EM)
  open import Cubical.ZCohomology.Base using (coHomK; coHomK-ptd)
  open import Cubical.ZCohomology.Properties using (isConnectedKn)
  open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_)
  open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
  open import StemSeven.NineRunClass using (at-unit)

  import FiveColumnsExtension as F

  module On (A : AbGroup ℓ-zero) (k : ℕ) where
    module Constant = F.On.Constant A

    private
      n = suc (suc (suc (suc (suc k))))
      σ = toSusp (S₊∙ 4)
      module E = Extend A n
      Z = coHomK-ptd (suc k)
      Y = EM∙ A n

      below : isProp (Z →∙ EM∙ A k)
      below u v = →∙Homogeneous≡ (isHomogeneousEM {G = A} k) (funExt λ x →
          cong (T.rec (hLevelEM A k) (fst u)) (isContr→isProp (isConnectedKn k) T.∣ x ∣ₕ T.∣ pt Z ∣ₕ)
        ∙ snd u ∙ sym (snd v)
        ∙ cong (T.rec (hLevelEM A k) (fst v)) (isContr→isProp (isConnectedKn k) T.∣ pt Z ∣ₕ T.∣ x ∣ₕ))

      level : isOfHLevel 6 (Z →∙ Y)
      level = isOfHLevel→∙EM (suc (suc (suc (suc k)))) 4 (isOfHLevel→∙EM (suc (suc (suc k))) 3 (isOfHLevel→∙EM (suc (suc k)) 2
        (isOfHLevel→∙EM (suc k) 1 (isOfHLevel→∙EM k 0 below))))

    module Product (f : coHomK-ptd n →∙ Y) where
      private
        multiply : coHomK 4 → Z →∙ Y
        fst (multiply x) z = fst f (x ⌣ₖ z)
        snd (multiply x) = cong (fst f) (⌣ₖ-0ₖ 4 (suc k) x) ∙ snd f

        l r : U → Z →∙ Y
        fst (l w) z = E.extend (λ x → fst (multiply T.∣ x ∣ₕ) z) w
        snd (l w) = cong (λ g → E.extend g w) (funExt λ x → snd (multiply T.∣ x ∣ₕ))
          ∙ Constant.constant n (pt Y) w
        r w = multiply (linear w)

        abstract
          agree : l ≡ r
          agree = isoFunInjective (elim.isIsoPrecompose σ 6 (λ _ → (Z →∙ Y) , level)
            (isConnectedFunSubtr 6 2 σ (isConnectedσ 3 (sphereConnected 4)))) l r
            (funExt λ x → →∙Homogeneous≡ (isHomogeneousEM {G = A} n)
              (funExt λ z → E.letter (λ y → fst (multiply T.∣ y ∣ₕ) z) x)
              ∙ cong multiply (sym (at-unit x)))

      mixed : (h : U → V) (c : V → coHomK (suc k)) →
        E.compare h (λ v x → fst f (_⌣ₖ_ {n = 4} T.∣ x ∣ₕ (c v)))
          ≡ (λ w → fst f (linear w ⌣ₖ c (h w)))
      mixed h c = funExt λ w → cong (λ g → fst (g w) (c (h w))) agree

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·; _ℤ[_]·_)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.ZCohomology.Base using (coHomK-ptd)
open import Cubical.ZCohomology.GroupStructure using (coHomGr)
import Cubical.Cohomology.EilenbergMacLane.Base as H
open import WordClasses using (module Step)
open import DividedCoordinates using (cup)
open import CohomologyCoordinates
open import EvenWordSquare using (module Four)
open import JamesSixteenCoefficient using (fourth; second)
import JamesSixteenCoefficient as C
import FourthWordPower as W
open import FiveClasses using (encode)
import FiveVanishNine as N
import FiveColumnsExtension as M
import FiveColumns
import CoefficientShift as Shift
import ChangeCoefficients as Change
import StemSeven.JamesReading as J
open import Cubical.Data.Nat using (ℕ; suc; zero; _·_)
open import Cubical.ZCohomology.Base using (coHom)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import Cubical.HITs.James.Base using (James)
open import StemSeven.JamesPowers using (mul; right)
import StemSeven.JamesInduction as Ind
import StemSeven.JamesProduct as P
import JamesSixteen
import FifthWordPower as Q

private
  abstract
    linear-agrees : S.∣ Four.linear ∣₂ ≡ S.∣ P.linear ∣₂
    linear-agrees = Ind.On.induction (S₊∙ 4) 4 Four.linear P.linear refl λ a w ih →
      cong (S.∣ Four.u ∘ a ∣₂ Cubical.ZCohomology.GroupStructure.+ₕ_) ih

    aligned : S.∣ linear ∣₂ ≡ S.∣ Four.linear ∘ fst encode ∣₂
    aligned = cong S.∣_∣₂ FiveClasses.linear ∙ cong (S.map (_∘ fst encode)) (sym linear-agrees)

  fifth = Q.quintic ∘ fst encode

module On (h : Ω (S₊∙ 5) →∙ Ω (S₊∙ 9))
  (p : h ∘∙ J.read-word ≡ toSuspPointed (S₊∙ 8) ∘∙ J.collapse)
  (A : AbGroup ℓ-zero) (two : (x : fst A) →
    pos 2 ℤ[ AbGroup→Group A ]· x ≡ GroupStr.1g (snd (AbGroup→Group A))) where
  private
    module Pair = FiveColumns.Summands V (S₊∙ 4) A 20
    module D = JamesSixteen.Classes16 A
    K = AbGroup→Group (H.coHomGr 20 A U)
    module B = GroupStr (snd K)
    X = coHomK-ptd 20 →∙ EM∙ A 20
    col = S.map (Extend.compare A 20 (fst h))

    abstract
      fourth-word : Coordinates 16 W.quartic (EM∙ A 16)
      fourth-word = subst (λ q → Coordinates 16 q (EM∙ A 16))
        (funExt λ w → cong W.quartic (secEq encode w))
        (transport-coordinates (invEquiv encode) 16 fourth (EM∙ A 16) D.lower)

      lower : Coordinates 20 fifth (EM∙ A 20)
      lower = transport-coordinates encode 20 Q.quintic (EM∙ A 20)
        (Step.raise A 3 14 W.quartic Q.quintic (Shift.On.shift 4 14 A (cup 4 16))
          (Shift.On.shifts 4 14 A (cup 4 16)) (λ f w x → With.At.add A 19 f _ _) fourth-word)

    mixed : X ≃ S.∥ (V → typ (S₊∙ 4) → EM A 20) ∥₂
    mixed = compEquiv (Shift.On.shift 4 14 A (cup 4 16) , Shift.On.shifts 4 14 A (cup 4 16))
      (compEquiv (realize 16 second (S₊∙ 4 →∙ EM∙ A 20 ∙) ,
        subst (Coordinates 16 second) (sym (With.sphere A 4 16)) D.upper)
        (S.map Pair.forget , Pair.mixed (N.On.away A 2 3 3 refl)))

    abstract
      odd : (k : ℕ) (x : fst K) → pos (suc (k · 2)) ℤ[ K ]· x ≡ x
      odd zero x = B.·IdR x
      odd (suc k) x = cong (x B.·_) (cong (x B.·_) (odd k x)
        ∙ Change.On.ModTwo.double A 19 two U x) ∙ B.·IdR x

      mixed-product : S.∣ linear ∣₂ ⌣ S.∣ second ∘ fst h ∣₂ ≡ mul 3 (mul 5 S.∣ fifth ∣₂)
      mixed-product = cong₂ _⌣_ aligned (C.On.formula h p)
        ∙ right 4 16 3 S.∣ Four.linear ∘ fst encode ∣₂ S.∣ fourth ∣₂
        ∙ cong (mul 3) (Q.fifth (fst encode))

      formula : (f : X) → col (fst mixed f) ≡ realize 20 fifth (EM∙ A 20) f
      formula f = cong S.∣_∣₂ (ExtensionProducts.On.Product.mixed A 15 f (fst h) second)
        ∙ cong (fst g) mixed-product
        ∙ homPresℤ· g (mul 5 S.∣ fifth ∣₂) (pos 3) ∙ odd 1 _
        ∙ homPresℤ· g S.∣ fifth ∣₂ (pos 5) ∙ odd 2 _
        where
        g : GroupHom (coHomGr 20 U) K
        g = Change.On.Map.induced A 19 f U

  abstract
    twenty : isEquiv col
    twenty = rCancelIsEquiv col (fst mixed)
      (subst isEquiv (sym (funExt formula)) lower) (snd mixed)
