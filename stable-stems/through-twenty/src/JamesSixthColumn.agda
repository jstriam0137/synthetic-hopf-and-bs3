{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesSixthColumn where

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·; _ℤ[_]·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)

private module Coefficient where
  -- The sixth column of the quadratic James map on ΩS⁵. In integral
  -- cohomology D₂D₄ = 15 D₆, and the sign of h*D₁ is immaterial at 2.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
  open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
  open import Cubical.Data.Nat using (isSetℕ; module PlusBis)
  import Cubical.HITs.Truncation as Tr
  open import Cubical.Homotopy.Connected using (module elim; isConnectedFunSubtr)
  open import Cubical.ZCohomology.Base
  open import Cubical.ZCohomology.GroupStructure
  open import Cubical.ZCohomology.RingStructure.CupProduct
  open import Cubical.ZCohomology.RingStructure.RingLaws using (assoc-⌣; -ₕDistₗ; -ₕDistᵣ)
  open import StemSeven.JamesPowers using (mul; right; left)
  open import StemThree.TwoPrimaryReadout using (multiply)
  import StemSeven.JamesReading as J
  import StemSeven.JamesQuadratic as Q
  import StemSeven.LoopPower as L
  import StemSeven.JamesProduct as P
  import StemSeven.JamesInduction as Ind
  open import EvenWordSquare using (module Four; module Eight; commute₄; commute₈)
  import FourthWordPower as W
  open import FiveClasses using (encode; quadratic)
  open import FiveRestriction using (U; V)
  import FiveVanishNine as N

  import JamesWordCancellation
  import EvenWordPowers
  import FifthWordPower as Q₅
  open import JamesSixteenCoefficient using (letter; second; fourth)
  import JamesSixteenCoefficient as C
  open import FiveVanish using (connected₄)
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)

  sextic = W.next 20 Q₅.quintic
  module M = EvenWordPowers.For 6
  cubic = M.power 2 ∘ fst N.Target.encode
  sixth = sextic ∘ fst encode

  private
    module A = Four.Even commute₄
    module B = M.Even commute₈
    G = coHomGr 24 U
    x : coHom 4 U
    x = S.∣ Four.linear ∘ fst encode ∣₂
    y : coHom 8 U
    y = S.∣ Four.quadratic ∘ fst encode ∣₂
    v : coHom 16 U
    v = S.∣ fourth ∣₂
    w : coHom 24 U
    w = S.∣ sixth ∣₂
    cancel = JamesWordCancellation.On.At.Along.cancel 2 1 connected₄ encode 6

    abstract
      linear-agrees : S.∣ Four.linear ∣₂ ≡ S.∣ P.linear ∣₂
      linear-agrees = Ind.On.induction (S₊∙ 4) 4 Four.linear P.linear refl λ a w ih →
        cong (S.∣ Four.u ∘ a ∣₂ +ₕ_) ih

      aligned : y ≡ S.∣ L.quadratic ∣₂
      aligned = cong (coHomFun 8 (fst encode))
        (Ind.On.induction (S₊∙ 4) 8 Four.quadratic P.quadratic refl λ a w ih →
          cong₂ _+ₕ_ (cong (S.∣ Four.u ∘ a ∣₂ ⌣_) (cong (coHomFun 4 w) linear-agrees)) ih)
        ∙ cong S.∣_∣₂ (sym quadratic)

      reassociate : x ⌣ (x ⌣ v) ≡ (x ⌣ x) ⌣ v
      reassociate = assoc-⌣ 4 4 16 x x v
        ∙ cong (λ p → subst (λ k → coHom k U) p ((x ⌣ x) ⌣ v))
          (isSetℕ _ _ (sym (PlusBis.+'-assoc 4 4 16)) refl) ∙ transportRefl _

      product : y ⌣ v ≡ mul 15 w
      product = cancel (y ⌣ v) (mul 15 w)
        (sym (left 8 16 2 y v) ∙ cong (_⌣ v) (sym (A.square (fst encode)))
          ∙ sym reassociate ∙ cong (x ⌣_) (Q₅.fifth (fst encode))
          ∙ right 4 20 5 x S.∣ Q₅.quintic ∘ fst encode ∣₂
          ∙ cong (mul 5) (Q₅.advance 15 5 W.quartic Q₅.fifth (fst encode))
          ∙ sym (multiply G w 5 6) ∙ multiply G w 2 15)

    pull = S.setTruncIso (elim.isIsoPrecompose (fst J.read-word) 10
      (λ _ → coHomK 8 , Tr.isOfHLevelTrunc 10)
      (isConnectedFunSubtr 10 2 _ J.M.read-connected))

  module On (h : Ω (S₊∙ 5) →∙ Ω (S₊∙ 9))
    (p : h ∘∙ J.read-word ≡ toSuspPointed (S₊∙ 8) ∘∙ J.collapse) where
    private
      a : coHom 8 U
      a = S.∣ letter ∘ fst h ∣₂
      b : coHom 16 U
      b = S.∣ second ∘ fst h ∣₂

      abstract
        back : Iso.fun pull y ≡ S.∣ Q.quadratic₂ ∣₂
        back = cong (Iso.fun pull) aligned ∙ cong S.∣_∣₂ (funExt L.quadratic-stage)

        stage : Iso.fun pull a ≡ S.∣ (λ w → Tr.∣ fst J.collapse w ∣ₕ) ∣₂
        stage = cong S.∣_∣₂ (funExt λ w → cong letter (cong (λ f → fst f w) p)
          ∙ cong Eight.linear (N.Target.one (fst J.collapse w))
          ∙ rUnitₖ 8 _)

        sign : (y ≡ a) ⊎ (y ≡ -ₕ a)
        sign = choose Q.collapse-calibration
          where
          d : coHom 8 (typ J.stage)
          d = S.∣ (λ w → Tr.∣ fst J.collapse w ∣ₕ) ∣₂
          choose : (S.∣ Q.quadratic₂ ∣₂ ≡ d) ⊎ (S.∣ Q.quadratic₂ ∣₂ ≡ -ₕ d) →
            (y ≡ a) ⊎ (y ≡ -ₕ a)
          choose (inl r) = inl (isoFunInjective pull y a (back ∙ r ∙ sym stage))
          choose (inr r) = inr (isoFunInjective pull y (-ₕ a) (back ∙ r ∙ cong -ₕ_ (sym stage)))

        long : y ⌣ b ≡ mul 3 (mul 15 w)
        long = cong (y ⌣_) (C.On.formula h p) ∙ right 8 16 3 y v ∙ cong (mul 3) product

        short : a ⌣ b ≡ mul 3 S.∣ cubic ∘ fst h ∣₂
        short = B.divided 1 (fst N.Target.encode ∘ fst h)

    module With (K : Group₀) (kill : (u : fst K) → GroupStr._·_ (snd K) u u ≡ GroupStr.1g (snd K)) where
      private
        module R = GroupStr (snd K)
        open IsGroupHom
        abstract
          agree : (g : GroupHom G K) → fst g (a ⌣ b) ≡ fst g (y ⌣ b)
          agree g = choose sign
            where
            choose : (y ≡ a) ⊎ (y ≡ -ₕ a) → fst g (a ⌣ b) ≡ fst g (y ⌣ b)
            choose (inl r) = cong (fst g) (cong (_⌣ b) (sym r))
            choose (inr r) = sym (cong (fst g) (cong (_⌣ b) r ∙ sym (-ₕDistₗ 8 16 a b))
              ∙ presinv (snd g) (a ⌣ b) ∙ self (fst g (a ⌣ b)))
              where
              self : (u : fst K) → R.inv u ≡ u
              self u = sym (R.·IdR _) ∙ cong (R.inv u R.·_) (sym (kill u)) ∙ R.·Assoc _ _ _
                ∙ cong (R._· u) (R.·InvL _) ∙ R.·IdL _

      abstract
        formula : (g : GroupHom G K) →
          (odd : (u : fst K) → pos 3 ℤ[ K ]· u ≡ u) →
          (fifteen : (u : fst K) → pos 15 ℤ[ K ]· u ≡ u) →
          fst g S.∣ cubic ∘ fst h ∣₂ ≡ fst g w
        formula g odd fifteen = sym (odd _) ∙ sym (homPresℤ· g _ (pos 3)) ∙ cong (fst g) (sym short)
          ∙ agree g ∙ cong (fst g) long ∙ homPresℤ· g _ (pos 3) ∙ odd _
          ∙ homPresℤ· g w (pos 15) ∙ fifteen _

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.ZCohomology.Base using (coHomK-ptd)
open import Cubical.ZCohomology.GroupStructure using (coHomGr)
import Cubical.Cohomology.EilenbergMacLane.Base as H
open import WordClasses using (module Step)
open import DividedCoordinates using (cup)
open import CohomologyCoordinates
open import JamesSixteenCoefficient using (fourth; second)
import FourthWordPower as W
open import FiveClasses using (encode)
open import FiveRestriction using (U; V; module Extend)
import FiveVanishNine as N
import FiveColumns
import CoefficientShift as Shift
import ChangeCoefficients as Change
import StemSeven.JamesReading as J

open import Cubical.Data.Nat using (ℕ; suc; zero; _·_)
open Coefficient using (cubic; sixth; sextic; module M)
import JamesSixteen
import FifthWordPower as Q
import FiveColumnsExtension as Ext

module On (h : Ω (S₊∙ 5) →∙ Ω (S₊∙ 9))
  (p : h ∘∙ J.read-word ≡ toSuspPointed (S₊∙ 8) ∘∙ J.collapse)
  (A : AbGroup ℓ-zero) (two : (x : fst A) →
    pos 2 ℤ[ AbGroup→Group A ]· x ≡ GroupStr.1g (snd (AbGroup→Group A))) where
  private
    module Pair = FiveColumns.Summands V (S₊∙ 4) A 24
    module D = JamesSixteen.Classes16 A
    K = AbGroup→Group (H.coHomGr 24 A U)
    module B = GroupStr (snd K)
    X = coHomK-ptd 24 →∙ EM∙ A 24
    col = S.map (Extend.compare A 24 (fst h))

    abstract
      fourth-word : Coordinates 16 W.quartic (EM∙ A 16)
      fourth-word = subst (λ q → Coordinates 16 q (EM∙ A 16))
        (funExt λ w → cong W.quartic (secEq encode w))
        (transport-coordinates (invEquiv encode) 16 fourth (EM∙ A 16) D.lower)

      fifth : Coordinates 20 Q.quintic (EM∙ A 20)
      fifth = Step.raise A 3 14 W.quartic Q.quintic (Shift.On.shift 4 14 A (cup 4 16))
        (Shift.On.shifts 4 14 A (cup 4 16)) (λ f w x → With.At.add A 19 f _ _) fourth-word

      lower : Coordinates 24 sixth (EM∙ A 24)
      lower = transport-coordinates encode 24 sextic (EM∙ A 24)
        (Step.raise A 3 18 Q.quintic sextic (Shift.On.shift 4 18 A (cup 4 20))
          (Shift.On.shifts 4 18 A (cup 4 20)) (λ f w x → With.At.add A 23 f _ _) fifth)

      second-word : Coordinates 16 M.quadratic (EM∙ A 16)
      second-word = subst (λ q → Coordinates 16 q (EM∙ A 16))
        (funExt λ w → cong M.quadratic (secEq N.Target.encode w))
        (transport-coordinates (invEquiv N.Target.encode) 16 second (EM∙ A 16) D.upper)

      upper : Coordinates 24 cubic (EM∙ A 24)
      upper = transport-coordinates N.Target.encode 24 (M.power 2) (EM∙ A 24)
        (Step.raise A 7 14 M.quadratic (M.power 2) (Shift.On.shift 8 14 A (cup 8 16))
          (Shift.On.shifts 8 14 A (cup 8 16)) (λ f w x → With.At.add A 23 f _ _) second-word)

    pure : X ≃ S.∥ (V → typ (S₊∙ 4) → EM A 24) ∥₂
    pure = compEquiv (realize 24 cubic (EM∙ A 24) , upper)
      (S.map Pair.include , Pair.pure (subst (λ Z → isContr S.∥ (V → typ Z) ∥₂)
        (sym (With.sphere A 4 20)) (N.On.away A 2 3 3 refl)))

    kill = Change.On.ModTwo.double A 23 two U
    abstract
      odd : (k : ℕ) (x : fst K) → pos (suc (k · 2)) ℤ[ K ]· x ≡ x
      odd zero x = B.·IdR x
      odd (suc k) x = cong (x B.·_) (cong (x B.·_) (odd k x) ∙ kill x) ∙ B.·IdR x

      formula : (f : X) → col (fst pure f) ≡ realize 24 sixth (EM∙ A 24) f
      formula f = cong S.∣_∣₂ (Ext.On.Constant.pure A 24 (fst h) (fst f ∘ cubic))
        ∙ Coefficient.On.With.formula h p K kill (Change.On.Map.induced A 23 f U) (odd 1) (odd 7)

  abstract
    twenty-four : isEquiv col
    twenty-four = rCancelIsEquiv col (fst pure)
      (subst isEquiv (sym (funExt formula)) lower) (snd pure)
