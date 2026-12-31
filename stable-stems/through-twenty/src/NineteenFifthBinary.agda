{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenFifthBinary where

-- The long axis is selected by an order-eight test in π₂₆ S⁷.
-- The other axis is the unique lift of 8W₆σ² through E₅.

private module NineteenFifthNormalized where
  -- The long axis is defined up to multiplication by a unit and
  -- addition of the involution. Reindex it by the stable class ξ.

  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.HITs.PropositionalTruncation as T
  open import OddSphereFiniteness using (module Odd)
  open import BinaryBounds using (Upper)
  open import NineteenFourthLower using (A₅; c₅)
  import NineteenMarked as Mark

  private module NineteenFiveLong where
    -- A dyadic lift of ξ has order eight. Its fourth multiple already
    -- stays nonzero on S⁷, since the same holds after stabilization.
    open import Cubical.Foundations.Prelude
    open import Cubical.HITs.Sn.Base using (S₊∙)
    open import Cubical.Homotopy.Group.Base using (π'Gr)
    open import ThreeByThree using (send; Period)
    open import SuspensionComposition using (iterate)
    open import DyadicScale using (doubles)
    open import NineteenHighFive using (high; X)
    open import NineteenFiveSymbol using (descends)
    open import NineteenExponent using (A; module P)
    import NineteenFifthHeight as Height
    import BinaryReach

    A₇ = π'Gr 25 (S₊∙ 7)
    E² = iterate 23 4 2
    private
      stabilize = iterate 25 6 39

    abstract
      long : (upper : Upper {A₅} 16 c₅) →
        T.∥ Σ[ x ∈ fst A₅ ] Period 8 A₅ x × (fst high x ≡ Mark.ξ) ∥₁
      long upper = T.map (λ { (v , p , k , t) → v , Height.Given.period upper k v t , p })
        (BinaryReach.lift c₅ high 3 Mark.ξ (sym (doubles X 3 Mark.ξ) ∙ Mark.period)
          descends (Odd.bounded 1 18))

      survives : (v : fst A₅) → fst high v ≡ Mark.ξ → ¬ Period 4 A₇ (fst E² v)
      survives v p q = Mark.long (doubles A 2 Mark.binary ∙ send {n = 4} P.binary Mark.ξ
        (subst (Period 4 X) p (send {n = 4} stabilize (fst E² v) q)))

      exists : (upper : Upper {A₅} 16 c₅) →
        T.∥ Σ[ v ∈ fst A₅ ] Period 8 A₅ v × (¬ Period 4 A₇ (fst E² v)) ∥₁
      exists upper = T.map (λ { (v , t , p) → v , t , survives v p }) (long upper)

  open import Cubical.Foundations.Prelude hiding (lift)
  open import ThreeByThree using (Period)
  open import Cubical.Foundations.Equiv using (compEquiv; invEquiv)
  open import Cubical.Data.Fin using (factorEquiv)
  open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete; EquivPresIsFinSet)
  open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
  open import ChosenCharts using (C; _⊕_)
  open import StableStems.Range using (module Stem)
  open import NineteenHighFive using (high)
  open import StemSeven.TorsionTransfer using (module Torsion)

  import SelectedFinite

  Five = Torsion.group A₅ c₅ 8

  module With (upper : Upper {A₅} 16 c₅) (e : GroupEquiv (C 8 ⊕ C 2) Five) where
    private
      test = isFinSet→Discrete (EquivPresIsFinSet (fst (Stem.step 19 24)) (Odd.finite 21 18))
      module Pick = SelectedFinite.At {fst Five} (λ v → fst high (fst v) ≡ Mark.ξ)
        (λ v → test (fst high (fst v)) Mark.ξ) using (choose)
    abstract
      lift : Σ[ v ∈ fst Five ] fst high (fst v) ≡ Mark.ξ
      lift = Pick.choose (compEquiv (invEquiv (factorEquiv {8} {2})) (fst e))
        (T.map (λ { (v , t , p) → (v , t) , p }) (NineteenFiveLong.long upper))
    chosen = fst (fst lift)
    stabilizes = snd lift
    order : Period 8 A₅ chosen × (¬ Period 4 NineteenFiveLong.A₇ (fst NineteenFiveLong.E² chosen))
    order = snd (fst lift) , NineteenFiveLong.survives chosen stabilizes

private module NineteenFiveChoice where
  -- Pick the first pair whose selected bracket has a dyadic lift
  -- of order eight after double suspension. The reversed stable
  -- bracket proves that this finite search succeeds.

  open import Cubical.Foundations.Prelude

  private module NineteenFiveSearch where
    -- Search only the two input classes. For each pair, the right-track
    -- selection determines one value in π₂₄ S⁵, and the long test uses
    -- its double suspension in π₂₆ S⁷.

    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Sigma using (_×_)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
    open import ThreeByThree using (Period)
    open import PrimeTransfer using (Reduced)
    open import BoundedSuspension using (Bounded)

    private module FiniteLongChoice where
      -- A finite family of candidate lifts with a decidable domain.
      -- A long image in a further target is enough to select a dyadic
      -- member of exact order eight already at the intermediate stage.
      open import Cubical.Foundations.Equiv using (_≃_)
      open import Cubical.Data.Nat using (ℕ)
      open import Cubical.Data.Fin.Base using (Fin)
      open import Cubical.Relation.Nullary using (¬_; Discrete; Dec; yes; no)
      open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
      open import Cubical.Algebra.Group.Morphisms
      open import StemSeven.TorsionTransfer using (Comm)
      open import LongSignal using (Tall; pull; module At)
      import SelectedFinite

      module Given {G K : Group₀} (c : Comm G) (small : Reduced 8 G) (d : Discrete (fst G))
          (bound : Bounded G) (h : GroupHom G K) (compare : Discrete (fst K))
          {I : Type₀} (Valid : I → Type₀) (prop : (i : I) → isProp (Valid i))
          (test : (i : I) → Dec (Valid i)) (eval : (i : I) → Valid i → fst G) where
        module R = At.Bounded G c small d bound using (keeps; part; period)
        value : (i : I) → Valid i → fst G
        value i v = R.part (eval i v)
        Big : fst G → Type₀
        Big x = ¬ Period 4 K (fst h x)
        Ready : I → Type₀
        Ready i = Σ[ v ∈ Valid i ] Big (value i v)
        Target = T.∥ Σ I Ready ∥₁

        private
          decide : (i : I) → Dec (Ready i)
          decide i with test i
          ... | no t = no λ w → t (fst w)
          ... | yes v with compare (pos 4 ℤ[ K ]· (fst h (value i v))) (GroupStr.1g (snd K))
          ... | no p = yes (v , p)
          ... | yes p = no λ { (w , t) → t (subst (λ z → Period 4 K (fst h (value i z))) (prop i v w) p) }

        abstract
          signal : {X : Group₀} (f : GroupHom K X) (i : I) (v : Valid i) →
            Tall X (fst f (fst h (eval i v))) → Target
          signal f i v t = T.∣ i , v , R.keeps h (eval i v) (pull f _ t) ∣₁

          choose : {m : ℕ} → Fin m ≃ I → Target → Σ[ x ∈ fst G ] Period 8 G x × Big x
          choose e p =
            let i , v , t = SelectedFinite.At.choose Ready decide e p in
            value i v , R.period (eval i v) , t

    open import Cubical.Foundations.HLevels using (isSetΠ; isProp×)
    open import Cubical.Relation.Nullary using (Discrete; Dec; yes; no)
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
    open import HigherStems.ScalarComposition using (degree)
    open import SuspensionComposition using (iterate; S)
    open import LongSignal using (Tall)
    open import NineteenFiveTracks using (P; B; U; V)
    open import NineteenHighFive using (X; high)
    open import NineteenFiveOpposite using (Pick; Bottom₅)
    open import NineteenFiveSignal using (module Check)
    open import SuspensionThrough using (split)
    import IndexedSuspensions as I
    import HigherStems.Toda as Br

    open ST using (∣_∣₂)

    Pairs = fst P × fst B
    Valid : Pairs → Type₀
    Valid z = Period 8 P (fst z) × Period 8 B (snd z)
    C₇ = π'Gr 25 (S 6)
    E² = iterate 23 4 2
    up = iterate 25 6 39
    Selection = (u : U) (v : V) → Period 8 P ∣ u ∣₂ → Period 8 B ∣ v ∣₂ →
      Br.Bracket.Candidate u (degree 7 8) (suspMap 21 v)

    private
      abstract
        link : (x : fst Bottom₅) → fst high x ≡ fst up (fst E² x)
        link x = I.Classes.unpack 64 45 (fst high x) (fst up (fst E² x)) (split 23 4 2 39 x)

        prop : (z : Pairs) → isProp (Valid z)
        prop z = isProp× (ST.squash₂ _ _) (ST.squash₂ _ _)

    module Given (selected : Selection) (d : Discrete (fst P)) (e : Discrete (fst B))
        (small : Reduced 8 Bottom₅) (finite : Bounded Bottom₅)
        (low : Discrete (fst Bottom₅)) (high₇ : Discrete (fst C₇)) where
      private
        test : (z : Pairs) → Dec (Valid z)
        test (a , b) with d (pos 8 ℤ[ P ]· a) (1π' 8) | e (pos 8 ℤ[ B ]· b) (1π' 22)
        ... | yes p | yes q = yes (p , q)
        ... | no t | _ = no λ v → t (fst v)
        ... | _ | no t = no λ v → t (snd v)

        value : (z : Pairs) → Valid z → fst Bottom₅
        value (a , b) = ST.elim2 {C = λ x y → Valid (x , y) → fst Bottom₅}
          (λ _ _ → isSetΠ λ _ → ST.squash₂)
          (λ u v t → fst (selected u v (fst t) (snd t))) a b

      module Scan = FiniteLongChoice.Given (π'-comm 22 {A = S 4}) small low finite
        E² high₇ Valid prop test value using (Target; choose; signal)
      open Scan public using (choose; Target)
      open Check Target T.squash₁ using (Goal)
      abstract
        pick : Pick Goal
        pick u v p q =
          let z , t = selected u v p q in T.∣ z , t , (λ h →
            Scan.signal up (∣ u ∣₂ , ∣ v ∣₂) (p , q) (subst (Tall X) (link z) h)) ∣₁

  private module NineteenFiveSelected where
    -- The two ambiguities in ⟨u,8,E v⟩ are controlled by W₅ and
    -- by the octonionic kernel. The second test is performed after
    -- selecting right tracks using η₆.

    open import Cubical.Algebra.Group.Morphisms
    open import StableStems.Range using (module Stem)
    open import LowProducts using (η)

    private module SixteenSeventhEta where
      -- Detection by η on S¹². The stable value of the nonzero class
      -- is ρη up to sign, and another η gives the marked class ρη².
      -- The joint test on S⁹ then reflects the result down to S⁷.
      open import Cubical.Foundations.Equiv using (retEq; invEq)
      open import Cubical.Data.Fin.Base using (fzero≠fone)
      import Cubical.Data.Sum as Sum
      import Cubical.Data.Empty as Empty
      open import Cubical.HITs.Sn.Base using (S₊∙)
      open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom; 1π'; -π')
      open import Cubical.Algebra.Group.Properties using (module GroupTheory)
      open import SuspensionComposition using (iterate; module Post)
      open import SuspendedEtaChain using (η₃)
      open import SixteenCanonicalLine using (module Twelve)
      open import SixteenLowerPassage using (A₁₂)
      open import SixteenNinthTrace using (invisible; kernel-test)
      import SixteenEleven
      import SixteenLeftEta
      import SixteenEtaInterchange
      import SeventeenMarked as M
      open IsGroupHom

      module A = SixteenEtaInterchange.At η₃ using (post; pre; rise; swap; up)
      post = π'∘∙Hom 22 (η 3)
      E² = iterate 22 6 2

      private
        abstract
          live : M.filtration-eight ≡ 1π' 63 → Empty.⊥
          live q = fzero≠fone (cong (λ u → fst (snd (snd u))) (sym (
            sym (retEq (fst M.chart) M.k)
            ∙ cong (invEq (fst M.chart)) (M.third ∙ q ∙ sym (pres1 (snd M.chart)))
            ∙ retEq (fst M.chart) _)))

          detects : isInjective A.post
          detects y p = Sum.rec (λ t → t) (λ t → Empty.rec (live
            (cong (fst A.pre) (sym SixteenLeftEta.image)
              ∙ presinv (snd A.pre) (fst A.up Twelve.generator)
              ∙ cong (-π' 62) (A.swap Twelve.generator
                ∙ cong (fst A.rise) (cong (fst A.post) (sym t) ∙ p)
                ∙ pres1 (snd A.rise))
              ∙ GroupTheory.inv1g (Stem.G 17 27)))) (Twelve.cases y)

      abstract
        reflects : (x : π' 23 (S₊∙ 7)) → isInKer post x → isInKer E² x
        reflects x p = kernel-test (fst E² x) (invisible x)
          (SixteenEleven.mono _ (detects (fst (iterate 22 6 5) x)
            (sym (Post.natural 22 6 5 (η 3) 5 x) ∙ cong (fst (iterate 22 5 5)) p
              ∙ pres1 (snd (iterate 22 5 5)))))

    open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; idEquiv; invEq; secEq)
    open import Cubical.Foundations.HLevels using (isPropΠ)
    open import Cubical.Data.Fin using (Fin; factorEquiv)
    open import Cubical.Data.Sigma using (≃-×)
    open import Cubical.Data.Int.Base using (pos)
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import StableStems.ClassicalLow using (first)
    open import StableSecond using (second-stem)
    open import StableStems.Third using (third-stem; third-stem-at-one)
    open import StemSeven.Cyclic120 using (module Chart)
    open import ThreeByThree using (Period)
    open import PeriodCharts using (along; period)
    open import SuspensionComposition using (S)
    open import BinaryFlagChart using (Four)
    open import SeventeenSix using (twenty-three-six)
    open import OddSphereFiniteness using (module Odd)
    open import FifteenOctonionCoordinates using (recover)
    open import FifteenSevenLower using (back)
    open SixteenSeventhEta using (reflects)
    open import SixteenEighthPassage using (kernel)
    open import SixteenNineSize using (ninth-exponent)
    open import NineteenFifthSquare using (kills)
    open import NineteenFiveTracks using (P; U; E; E'; module By)
    import NuOctonionicKernel
    import ThirdGeneratorTest
    import StemSeven.EtaPre as Pre
    open ST using (∣_∣₂)
    open IsGroupHom

    private
      module K = NuOctonionicKernel.At 22 using (kills; post)
      e = fst (Stem.step 9 3)
      G = π'Gr 23 (S 4)
      space : Fin 16 ≃ fst Four
      space = compEquiv (invEquiv (factorEquiv {2} {8}))
        (≃-× (idEquiv _) (compEquiv (invEquiv (factorEquiv {2} {4}))
          (≃-× (idEquiv _) (invEquiv (factorEquiv {2} {2})))))
      abstract
        mono : isInjective E
        mono x t = sym (recover x) ∙ cong (fst back) t ∙ pres1 (snd back)

        special : (x : π' 23 (S 6)) → isInKer (π'∘∙Hom 22 (η 3)) x →
          isInKer K.post (fst E' x)
        special x t = T.rec (ST.squash₂ _ _) (λ { (v , p) →
          cong (fst K.post) (sym p) ∙ K.kills (λ y → T.∣ invEq e y , secEq e y ∣₁) v (ninth-exponent v) })
          (kernel (fst E' x) (reflects x t))

        all : (u : U) (x : π' 23 (S 6)) → isInKer (π'∘∙Hom 22 (η 3)) x →
          isInKer (π'∘∙Hom 23 u) (fst E' x)
        all u = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _)) λ g p →
          let h = Pre.With.At.by g (S 4) in ThirdGeneratorTest.At.kills (third-stem 0) h
            (cong (fst h) (third-stem-at-one 0) ∙ special ∣ g ∣₂ p) ∣ u ∣₂

        two : Period 2 (π'Gr 6 (S 5)) ∣ η 3 ∣₂
        two = Chart.period 1 _ (first 3) ∣ η 3 ∣₂

        four : (x : π' 8 (S 5)) → Period 4 (π'Gr 7 (S 5)) x
        four = along 4 (second-stem 2) (period 1 2)

    module Selection = By.With (η 3) two four mono (Odd.finite 2 15)
      (invEquiv (compEquiv space (fst twenty-three-six))) kills all using (module At)
    open Selection.At public using (selected)

  open import Cubical.Foundations.Equiv using (_≃_; compEquiv; idEquiv; invEquiv)
  open import Cubical.Data.Nat using (ℕ; _·_)
  open import Cubical.Data.Fin using (Fin; factorEquiv)
  open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
  open import Cubical.Data.Sigma using (_×_; ≃-×)
  open import Cubical.Homotopy.Group.Base using (π'-comm)
  import Cubical.HITs.PropositionalTruncation as T
  open import ThreeByThree using (send; Period)
  open import PrimeTransfer using (Reduced)
  open import StableStems.Third using (third-stem)
  open import SuspensionComposition using (S)
  open import OddSphereFiniteness using (module Odd)
  open import DyadicScale using (doubles)
  open import FifteenComplete using (twenty-two-seven)
  open import LongSignal using (Tall; module At)
  open import NineteenHighFive using (X)
  open import NineteenExponent using (A; module P)
  open NineteenFiveSearch using (Pairs; module Given)
  open NineteenFiveSelected using (selected)
  open import NineteenFiveSymbol using () renaming (module Given to Dual)
  import NineteenMarked as Mark
  open import NineteenFiveOpposite using () renaming (Bottom₅ to A₅)
  open import Cubical.Relation.Nullary using (¬_)
  open NineteenFiveSearch using (C₇; E²)

  private
    pair : {I J : Type₀} {m n : ℕ} → Fin m ≃ I → Fin n ≃ J → Fin (m · n) ≃ (I × J)
    pair {m = m} {n} e f = compEquiv (invEquiv (factorEquiv {m} {n})) (≃-× e f)
    labels : Fin (24 · (4 · (16 · 15))) ≃ Pairs
    labels = pair (fst (third-stem 0)) (compEquiv
      (pair (pair (idEquiv (Fin 2)) (idEquiv (Fin 2))) (pair
        (pair (idEquiv (Fin 8)) (idEquiv (Fin 2)))
        (pair (idEquiv (Fin 3)) (idEquiv (Fin 5))))) (fst twenty-two-seven))

    abstract
      stable : Tall X Mark.ξ
      stable = At.eight X (π'-comm 63 {A = S 45}) Mark.ξ
        (sym (doubles X 3 Mark.ξ) ∙ Mark.period)
        (λ p → Mark.long (doubles A 2 Mark.binary ∙ send {n = 4} P.binary Mark.ξ p))

  module With (reduced : Reduced 8 A₅) where
    private
      module Scan = Given selected (isFinSet→Discrete (Odd.finite 1 2))
        (isFinSet→Discrete (Odd.finite 2 14)) reduced (Odd.bounded 1 18)
        (isFinSet→Discrete (Odd.finite 1 18)) (isFinSet→Discrete (Odd.finite 2 18))
        using (Target; choose; pick)
      module Proof = Dual.With Scan.Target T.squash₁ Scan.pick using (detected)

    abstract
      marked : Σ[ v ∈ fst A₅ ] Period 8 A₅ v × (¬ Period 4 C₇ (fst E² v))
      marked = Scan.choose labels (Proof.detected stable)

open import Cubical.Foundations.Prelude
open import NineteenMiddleBinary using (module S₇)
open import NineteenFifthMono using (mono)
open import NineteenFourthLower using (five)
open import NineteenSixKernel using (kernel)
import NineteenFifthHeight
import NineteenLowUpper

import NineteenFifthChart
import NineteenSixChart

module Upper = NineteenLowUpper.From S₇.chart S₇.period
upper = Upper.five kernel mono
module Chosen = NineteenFiveChoice.With (NineteenFifthHeight.Given.reduced upper) using (marked)
module Fifth = NineteenFifthChart.From S₇.chart S₇.period mono five
  using (module For; choice; nonzero; z; zero)
private module Sixth = NineteenSixChart.From.With S₇.chart S₇.period mono five using (module For)

period = NineteenFifthHeight.Given.period upper
private
  module Raw = Fifth.For (fst Chosen.marked) (snd Chosen.marked) using (chart)
module Axis = NineteenFifthNormalized.With upper Raw.chart
long = Axis.chosen
stabilizes = Axis.stabilizes
short = Fifth.z
open Fifth public using (nonzero; zero; choice)
open Fifth.For long Axis.order public using (chart; initial; second; exponent)
first = initial
open Sixth.For long Axis.order public using () renaming
  (chart to six; exponent to period-six)
