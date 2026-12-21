{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthJamesColumn where

module Eighth where
  -- The next divided power on ΩS³. The linear multiplication law
  -- is the eighth step of StemSeven.JamesPowers.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.GroupoidLaws using (cong₂Funct; rUnit)
  open import Cubical.Data.Nat using (ℕ; zero; suc; isSetℕ; module PlusBis)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Sum.Base using (inl)
  open import Cubical.Algebra.AbGroup.Properties using (ℤ·isHom)
  open import Cubical.HITs.Sn using (S₊; S₊∙)
  open import Cubical.HITs.Susp using (north; south; merid)
  import Cubical.HITs.SetTruncation as ST
  import Cubical.HITs.James.Base as J
  open import Cubical.ZCohomology.Base
  open import Cubical.ZCohomology.GroupStructure
  open import Cubical.ZCohomology.RingStructure.CupProduct
  open import Cubical.ZCohomology.RingStructure.RingLaws
  open import Cubical.ZCohomology.RingStructure.GradedCommutativity
  open import JamesThreeLetterProduct using (linear)
  open import StemSeven.JamesPowers using (S; W; u; mul; mulK; represented; right; Power)
  import StemSeven.JamesInduction as Ind

  open import NineJamesPowers using (sextic)
  open import SeventhDividedPower using (septic; seventh)

  private
    -- Give the unital James recursion separately so that the boundary
    -- check is independent of the degree of the divided power.
    module Fold {Y : Type₀} (empty : Y) (step : S → W → Y → Y)
      (unit : (w : W) (y : Y) → y ≡ step north w y) where
      run : W → Y
      run J.[] = empty
      run (x J.∷ w) = step x w (run w)
      run (J.unit w i) = unit w (run w) i

  octic : W → coHomK 16
  octic = Fold.run (0ₖ 16) (λ x w y → (u x ⌣ₖ septic w) +ₖ y)
    (λ w y → sym (lUnitₖ 16 y) ∙ cong (_+ₖ y) (sym (0ₖ-⌣ₖ 2 14 (septic w))))

  private
    sq : (x : S) → (u x ⌣ₖ u x) ≡ 0ₖ 4
    sq north = refl
    sq south = refl
    sq (merid a i) k = (cong₂Funct (_⌣ₖ_ {n = 2} {m = 2})
      (cong u (merid a)) (cong u (merid a))
      ∙ sym (rUnit (λ j → u (merid a j) ⌣ₖ u north))
      ∙ (λ t j → ⌣ₖ-0ₖ 2 2 (u (merid a j)) t)) k i

    vanish : (k : ℕ) → mulK k (0ₖ 16) ≡ 0ₖ 16
    vanish zero = refl
    vanish (suc k) = lUnitₖ 16 _ ∙ vanish k

    module _ {A : Type₀} where
      swap : (x y : coHom 2 A) → x ⌣ y ≡ y ⌣ x
      swap x y = gradedComm'-⌣ 2 2 x y ∙ even _ ∙ transportRefl _
        where
        even : (b : coHom 4 A) → (-ₕ'^ 2 · 2) b ≡ b
        even = ST.elim (λ _ → ST.isSetPathImplicit) (λ f → cong ST.∣_∣₂
          (funExt λ t → -ₖ'-gen-inl-left 2 2 tt (inl tt) (f t)))

      expand : (a b : coHom 2 A) (c : coHom 12 A) (d : coHom 14 A) (e : coHom 16 A) →
        a ⌣ a ≡ 0ₕ 4 → b ⌣ c ≡ mul 7 d → b ⌣ d ≡ mul 8 e →
        (a +ₕ b) ⌣ ((a ⌣ c) +ₕ d) ≡ mul 8 ((a ⌣ d) +ₕ e)
      expand a b c d e aa bc bd =
        rightDistr-⌣ 2 14 a b _
        ∙ cong₂ _+ₕ_ (leftDistr-⌣ 2 14 a _ _
          ∙ cong (_+ₕ t) (assoc a a c ∙ cong (_⌣ c) aa ∙ 0ₕ-⌣ 4 12 c) ∙ lUnitₕ 16 t)
          (leftDistr-⌣ 2 14 b _ _ ∙ cong₂ _+ₕ_
            (assoc b a c ∙ cong (_⌣ c) (swap b a) ∙ sym (assoc a b c)
              ∙ cong (a ⌣_) bc ∙ right 2 14 7 a d) bd)
        ∙ assocₕ 16 t (mul 7 t) (mul 8 e)
        ∙ sym (ℤ·isHom (pos 8) (coHomGroup 16 A) t e)
        where
        t = a ⌣ d
        assoc : (x y : coHom 2 A) (z : coHom 12 A) → x ⌣ (y ⌣ z) ≡ (x ⌣ y) ⌣ z
        assoc x y z = assoc-⌣ 2 2 12 x y z
          ∙ cong (λ p → subst (λ k → coHom k A) p ((x ⌣ y) ⌣ z))
            (isSetℕ _ _ (sym (PlusBis.+'-assoc 2 2 12)) refl) ∙ transportRefl _

    module I = Ind.On (S₊∙ 2) 16 (λ w → linear w ⌣ₖ septic w) (λ w → mulK 8 (octic w))

    go : {A : Type₀} (x : A → S) (v : A → W) → I.Law v → I.Law (λ t → x t J.∷ v t)
    go x v h = expand ST.∣ (λ t → u (x t)) ∣₂ ST.∣ (λ t → linear (v t)) ∣₂
      ST.∣ (λ t → sextic (v t)) ∣₂ ST.∣ (λ t → septic (v t)) ∣₂ ST.∣ (λ t → octic (v t)) ∣₂
      (cong ST.∣_∣₂ (funExt λ t → sq (x t))) (seventh v)
      (h ∙ sym (represented 16 8 (λ t → octic (v t))))
      ∙ represented 16 8 (λ t → octic (x t J.∷ v t))

  abstract
    eighth : Power 14 8 septic octic
    eighth v = cong (ST.map (λ f a → f (v a)))
      (I.induction (0ₖ-⌣ₖ 2 14 (0ₖ 14) ∙ sym (vanish 8)) go)
      ∙ sym (represented 16 8 (λ t → octic (v t)))

module Coefficient where
  -- On eighth divided powers the integral James multiplier is 105.
  -- The two sign choices in degree four cancel before passage to mod two.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
  open import Cubical.Foundations.Equiv using (equivToIso)
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Foundations.Pointed using (_→∙_)
  open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
  open import Cubical.Data.Int using (ℤ; pos; abs; ·lCancel)
  open import Cubical.Data.Nat using (ℕ; suc; zero; _·_; isSetℕ; snotz; module PlusBis)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom; compGroupIso; invGroupIso)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·)
  open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
  import Cubical.HITs.SetTruncation as ST
  import Cubical.HITs.PropositionalTruncation as PT
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
  open import Cubical.ZCohomology.Base
  open import Cubical.ZCohomology.GroupStructure
  open import Cubical.ZCohomology.RingStructure.CupProduct
  open import Cubical.ZCohomology.RingStructure.RingLaws using (assoc-⌣; -ₕDistₗ; -ₕDistᵣ)
  open import StemSeven.ProjectiveExtension using (L)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import StemSeven.WordCoordinates using (D₁; D₄; D₅; encode; tenth)
  open import StemSeven.MiddleCoordinates using (D₂)
  open import StemSeven.JamesPowers using (mul; right; left; square; fifth)
  open import NineJamesPowers using (sextic; sixth)
  import StemSeven.WordDerivative as Deriv
  import StemSeven.RimRunClasses as James
  import StemSeven.LoopPower as Five
  import JamesCoefficients as C
  import Cubical.Cohomology.EilenbergMacLane.Base as H
  import ChangeCoefficients as Change
  open import Cubical.Algebra.Group.Morphisms using (GroupIso)
  open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
  open import Cubical.HITs.Sn using (S₊∙)
  open import NineJamesCoefficient using (D₆; product)
  open import JamesMixedFourteen using (D₇)
  open import SeventhDividedPower using (seventh)
  open Eighth using (octic; eighth)
  open import JamesSixteenCoefficient using (fourth)
  open import EvenWordSquare using (module Four)
  import FiveClasses as F
  import FourthWordPower as W
  import StemSeven.JamesProduct as P
  import StemSeven.JamesInduction as Ind

  D₈ : coHom 16 L
  D₈ = ST.∣ octic ∘ fst encode ∣₂

  private
    G = coHomGr 16 L
    coordinate₁₂ = compGroupIso (invGroupIso (coHomIso 12 (equivToIso encode)))
      (compGroupIso (Deriv.On.shift 10)
        (compGroupIso (coHomIso 10 (equivToIso encode)) (fst tenth)))
    coordinate₁₆ = compGroupIso (invGroupIso (coHomIso 16 (equivToIso encode)))
      (compGroupIso (Deriv.On.shift 14) (compGroupIso (Deriv.On.shift 12)
        (compGroupIso (coHomIso 12 (equivToIso encode)) coordinate₁₂)))

    abstract
      cancel : (d : ℕ) (coord : GroupIso (coHomGr d L) ℤGroup)
        (k : ℕ) (u v : coHom d L) → mul (suc k) u ≡ mul (suc k) v → u ≡ v
      cancel d coord k u v p = isoFunInjective (fst coord) u v
        (·lCancel n (fst read u) (fst read v)
          (ℤ·≡· n (fst read u) ∙ sym (homPresℤ· read u n)
          ∙ cong (fst read) p ∙ homPresℤ· read v n
          ∙ sym (ℤ·≡· n (fst read v))) (λ q → snotz (cong abs q)))
        where
        n : ℤ
        n = pos (suc k)
        read : GroupHom (coHomGr d L) ℤGroup
        read = GroupIso→GroupHom coord

      reassociate : D₁ ⌣ (D₁ ⌣ D₆) ≡ (D₁ ⌣ D₁) ⌣ D₆
      reassociate = assoc-⌣ 2 2 12 D₁ D₁ D₆
        ∙ cong (λ p → subst (λ k → coHom k L) p ((D₁ ⌣ D₁) ⌣ D₆))
          (isSetℕ _ _ (sym (PlusBis.+'-assoc 2 2 12)) refl) ∙ transportRefl _

      divided : D₂ ⌣ D₆ ≡ mul 28 D₈
      divided = cancel 16 coordinate₁₆ 1 _ _
        (sym (left 4 12 2 D₂ D₆) ∙ cong (_⌣ D₆) (sym (square (fst encode)))
          ∙ sym reassociate ∙ cong (D₁ ⌣_) (seventh (fst encode))
          ∙ right 2 14 7 D₁ D₇ ∙ cong (mul 7) (eighth (fst encode))
          ∙ sym (multiply G D₈ 7 8) ∙ multiply G D₈ 2 28)

      linear-agrees : ST.∣ Four.linear ∣₂ ≡ ST.∣ P.linear ∣₂
      linear-agrees = Ind.On.induction (S₊∙ 4) 4 Four.linear P.linear refl λ a w ih →
        cong (ST.∣ Four.u ∘ a ∣₂ +ₕ_) ih

      aligned : ST.∣ Four.quadratic ∘ fst F.encode ∣₂ ≡ ST.∣ Five.quadratic ∣₂
      aligned = cong (coHomFun 8 (fst F.encode))
        (Ind.On.induction (S₊∙ 4) 8 Four.quadratic P.quadratic refl λ a w ih →
          cong₂ _+ₕ_ (cong (ST.∣ Four.u ∘ a ∣₂ ⌣_) (cong (coHomFun 4 w) linear-agrees)) ih)
        ∙ cong ST.∣_∣₂ (sym F.quadratic)

  module On (h : James.U →∙ James.V) (p : James.Agreement h) where
    private module M = C.On h p
    open M using (a; b)

    d : coHom 16 L
    d = ST.∣ fourth ∘ fst h ∣₂

    private
      w = fst F.encode ∘ fst h
      z : coHom 12 L
      z = ST.∣ W.cubic ∘ w ∣₂

      abstract
        first : ST.∣ Four.linear ∘ w ∣₂ ≡ a
        first = cong (coHomFun 4 (fst h)) (cong (coHomFun 4 (fst F.encode)) linear-agrees
          ∙ cong ST.∣_∣₂ (sym F.linear))

        normalized : z ≡ a ⌣ D₄
        normalized = cancel 12 coordinate₁₂ 2 _ _
          (sym (W.third w) ∙ cong₂ _⌣_ first (cong (coHomFun 8 (fst h)) aligned ∙ M.eight)
            ∙ right 4 8 3 a D₄)

        orient : a ⌣ (a ⌣ D₄) ≡ D₂ ⌣ (D₂ ⌣ D₄)
        orient = choose M.four
          where
          choose : (a ≡ D₂) ⊎ (a ≡ -ₕ D₂) → a ⌣ (a ⌣ D₄) ≡ D₂ ⌣ (D₂ ⌣ D₄)
          choose (inl r) = cong (λ x → x ⌣ (x ⌣ D₄)) r
          choose (inr r) = cong (λ x → x ⌣ (x ⌣ D₄)) r
            ∙ cong ((-ₕ D₂) ⌣_) (sym (-ₕDistₗ 4 8 D₂ D₄))
            ∙ sym (-ₕDistₗ 4 12 D₂ (-ₕ (D₂ ⌣ D₄)))
            ∙ cong -ₕ_ (sym (-ₕDistᵣ 4 12 D₂ (D₂ ⌣ D₄)))
            ∙ GroupTheory.invInv G (D₂ ⌣ (D₂ ⌣ D₄))

    abstract
      formula : d ≡ mul 105 D₈
      formula = cancel 16 coordinate₁₆ 3 _ _
        (sym (W.fourth w) ∙ cong₂ _⌣_ first normalized ∙ orient
          ∙ cong (D₂ ⌣_) product ∙ right 4 12 15 D₂ D₆
          ∙ cong (mul 15) divided ∙ sym (multiply G D₈ 15 28) ∙ multiply G D₈ 4 105)

-- The pure column of degree sixteen for ΩS³ → ΩS⁵. The mixed
-- coordinate vanishes and the pure coefficient 105 acts as the
-- identity with coefficients of exponent two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (ℕ; suc; zero; _·_)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.ZCohomology.Base using (coHomK-ptd; coHomK)
open import Cubical.ZCohomology.GroupStructure using (coHomGr)
import Cubical.Cohomology.EilenbergMacLane.Base as H
open import StemSeven.ProjectiveExtension using (L)
open import StemSeven.WordCoordinates using (encode)
open import NineJamesPowers using (sextic)
open import SeventhDividedPower using (septic)
open Eighth using (octic)
open Coefficient using (D₈)
open import JamesSixteenCoefficient using (fourth)
open import JamesRestriction using (V)
open import CohomologyCoordinates
open import DividedCoordinates using (cup)
open import WordClasses using (module Step)
open import FibreCohomology using (fibre)
open import LoopDetection using (Mod)
import BouquetCohomology as BC
import MixedProduct as P
import MixedExtension as M
import CoefficientShift as Shift
import ChangeCoefficients as Change
import NineJamesCoordinates as R
import FiveVanish as Vanish
import OddJames
import JamesSixteen
import JamesMixedFourteen
import NineJamesBouquet as Bouquet
import JamesRestriction as J
import JamesTest
import JamesColumnFourteen
import BottomConnectivity as Bottom
import JamesConnectivity
import LoopCancellation

private
  abstract
    pullback : {X Y : Type₀} (e : X ≃ Y) (n : ℕ) (u : Y → coHomK n) (K : Pointed₀)
      → Coordinates n (u ∘ fst e) K → Coordinates n u K
    pullback e n u K c = subst (λ v → Coordinates n v K)
      (funExt λ y → cong u (secEq e y))
      (transport-coordinates (invEquiv e) n (u ∘ fst e) K c)

  module Coordinates16 (A : AbGroup ℓ-zero) where
    abstract
      twelve : Coordinates 12 sextic (EM∙ A 12)
      twelve = pullback encode 12 sextic (EM∙ A 12) (R.On.U₁₂ A)

      fourteen : Coordinates 14 septic (EM∙ A 14)
      fourteen = Step.raise A 1 10 sextic septic (Shift.On.shift 2 10 A (cup 2 12))
        (Shift.On.shifts 2 10 A (cup 2 12)) (λ f w x → With.At.add A 13 f _ _) twelve

      coordinate : Coordinates 16 (octic ∘ fst encode) (EM∙ A 16)
      coordinate = transport-coordinates encode 16 octic (EM∙ A 16)
        (Step.raise A 1 12 septic octic (Shift.On.shift 2 12 A (cup 2 14))
          (Shift.On.shifts 2 12 A (cup 2 14)) (λ f w x → With.At.add A 15 f _ _) fourteen)

module On (h : JamesTest.James) (p : JamesTest.Agreement h) where
  module D = JamesColumnFourteen.On h p
  module F = D.F
  module G = D.G
  private
    module Column (A : AbGroup ℓ-zero) (two : (x : fst A) →
      pos 2 ℤ[ AbGroup→Group A ]· x ≡ GroupStr.1g (snd (AbGroup→Group A))) where

      module B = BC.On (fst h) A
      module P₁₆ = P.On V A 16
      K = AbGroup→Group (H.coHomGr 16 A L)
      module U = GroupStr (snd K)
      kill = Change.On.ModTwo.double A 15 two L

      odd : (k : ℕ) (x : fst K) → pos (suc (k · 2)) ℤ[ K ]· x ≡ x
      odd zero x = U.·IdR x
      odd (suc k) x = cong (x U.·_) (cong (x U.·_) (odd k x) ∙ kill x) ∙ U.·IdR x

      source : (coHomK-ptd 16 →∙ EM∙ A 16) ≃ B.source 16
      source = compEquiv (realize 16 fourth (EM∙ A 16) , JamesSixteen.Classes16.lower A)
        (S.map P₁₆.include , P₁₆.pure (subst (λ Z → isContr S.∥ (V → Z) ∥₂)
          (sym (OddJames.On.sphere A 2 14)) (Vanish.On.degree A 3)))

      abstract
        square : (f : coHomK-ptd 16 →∙ EM∙ A 16) →
          B.column 16 (fst source f) ≡ realize 16 (octic ∘ fst encode) (EM∙ A 16) f
        square f = cong S.∣_∣₂ (M.On.Constant.pure A 16 (fst h) (fst f ∘ fourth))
          ∙ cong (fst g) (Coefficient.On.formula h p)
          ∙ homPresℤ· g D₈ (pos 105) ∙ odd 52 _
          where
          g : GroupHom (coHomGr 16 L) K
          g = Change.On.Map.induced A 15 f L

        sixteen : isEquiv (B.column 16)
        sixteen = rCancelIsEquiv (B.column 16) (fst source)
          (subst isEquiv (sym (funExt square)) (Coordinates16.coordinate A)) (snd source)

        below : B.Below 17
        below = (JamesMixedFourteen.Comparison.below h p A two , sixteen) , B.odd 8

  abstract
    acyclic : Mod 2 G.fib 15
    acyclic A two = fibre (fst D.X.j) (Bottom.Fibre.connected h) A 15
      (isEquiv→isEmbedding (J.restriction (fst h) refl (fst D.X.j) (λ _ → refl) A 16
        (Bouquet.On.embedding (fst h) A 17 (Column.below A two)))) (pt F.fib)

  module Cancellation = LoopCancellation.For G.fib (JamesConnectivity.On.connected-four h p) 12 acyclic
