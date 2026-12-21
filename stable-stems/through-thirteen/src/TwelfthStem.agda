{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthStem where

-- The vanishing criterion and its converse. The main statements
-- at the end use the actual double suspension from S⁵.
open import TwelfthUpper using (module Diagram; module Obstructions)
open import TwelfthLower using (module Middle; module AtSix; module AtSeven)
open import TwelfthTen using (module Columns)

module Bounds where
  -- The two James columns control the upper unstable groups.
  -- These bounds are used to construct the marked charts.
  open import Cubical.Foundations.Prelude
  open import Cubical.Data.Nat using (ℕ) renaming (_·_ to _*_)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Group.Base using (1π')
  open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
  open import StableStems.ClassicalLow using (first)
  open import StableSecond using (second-stem)
  open import StemSeven.Cyclic120 using (module Chart)
  open import StemThree.FiniteFamilyBound using (Bound; ImageBound)
  open import StemThree.GroupImageBound using (extension-from-lift)
  open import CyclicKernel using (halve)
  open Diagram
  open Obstructions using (W₁₂η; η₂₃)

  Nonzero = ¬ (W₁₂η ≡ 1π' 24)

  private
    module C = Chart 1 Ten.Z (second-stem 15)
    module D = Chart 1 Eleven.Z (first 18)

  opaque
    eleven : (m : ℕ) → ImageBound m (fst E₁₀) → Bound (2 * m) (fst A₁₁)
    eleven m = extension-from-lift (idGroupHom {G = A₁₁}) H₁₁ {m = 2} {n = m} (fst E₁₀)
      (λ l f → C.bound l (λ i → fst H₁₁ (f i))) Ten.exact

    twelve : (m : ℕ) → Bound m (fst A₁₁) → Bound (2 * m) (fst A₁₂)
    twelve m b = extension-from-lift (idGroupHom {G = A₁₂}) H₁₂ {m = 2} {n = m} (fst E₁₁)
      (λ l f → D.bound l (λ i → fst H₁₂ (f i))) Eleven.exact
      (λ l f → T.map (λ { (v , t) → v , λ i j q → cong (fst E₁₁) (t i j q) }) (b l f))

    -- The nonzero Whitehead composite halves the bound.
    thirteen : Nonzero → Bound 4 (fst A₁₂) → Bound 2 (fst A₁₃)
    thirteen nz = halve E₁₂ onto-E₁₂ W₁₂η (Twelve.Current.killed η₂₃) nz 2

module Obstruction where
  -- If all stable classes come from S⁷, both James generators can be
  -- adjusted to have zero stable image. The single nonzero class in
  -- ker E₁₃ cannot account for both. Hence ker E₁₂ must be nonzero.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import Cubical.Foundations.Univalence using (hPropExt)
  open import Cubical.Data.Nat using (snotz; suc)
  open import Cubical.Data.Int.Base using (ℤ; pos; negsuc)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Data.Sum.Base as Sum using (inl; inr)
  import Cubical.Data.Empty as Empty
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.Base using (1π')
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.Morphisms using
    (GroupHom; isInIm; isInKer; isInjective; isSurjective; IsGroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono; isPropIsSurjective)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; ℤ·-negsuc)
  open import StableStems.TwoValues using (module Pair)
  open import StableStems.ClassicalLow using (first)
  open import StableSecond using (second-stem)
  open import StemSeven.Cyclic120 using (module Chart)
  open import SuspensionComposition using (iterate)
  open import TwelfthStabilization using (rise; module With)
  import SquareOrder
  import ZetaTail
  open Diagram
  open Obstructions using (W₁₃; W₁₂η)
  open Bounds using (Nonzero)
  open Columns using (eleven-mono)
  open IsGroupHom

  private
    module A = GroupStr (snd A₁₃)
    module B = Pair A₁₃ W₁₃ (SquareOrder.OddSquare.On.twice 10 72 refl)
    module C = Chart 1 Ten.Z (second-stem 15)
    module D = Chart 1 Eleven.Z (first 18)

    multiples : (z : ℤ) → B.Either (z ℤ[ A₁₃ ]· W₁₃)
    multiples (pos n) = B.times n
    multiples (negsuc n) with B.times (suc n)
    ... | inl p = inl (ℤ·-negsuc A₁₃ n W₁₃ ∙ cong A.inv p ∙ GroupTheory.inv1g A₁₃)
    ... | inr p = inr (ℤ·-negsuc A₁₃ n W₁₃ ∙ cong A.inv p
      ∙ sym (GroupTheory.invUniqueR A₁₃ {g = W₁₃} {h = W₁₃} B.square))

    abstract
      only : (x : fst A₁₃) → isInKer E₁₃ x → ¬ (x ≡ A.1g) → x ≡ W₁₃
      only x t nz = T.rec (A.is-set _ _) (λ { (z , p) →
        Sum.rec (λ r → Empty.rec (nz (sym p ∙ r))) (λ r → sym p ∙ r) (multiples z) })
        (Thirteen.kernel→multiple x t)

    module Subtract {G Y Z : Group₀} (f : GroupHom G Y) (h : GroupHom G Z) where
      module X = GroupStr (snd G)
      module V = GroupStr (snd Y)
      module W = GroupStr (snd Z)
      abstract
        adjust : (x v : fst G) → fst f v ≡ fst f x → isInKer h v → ¬ isInKer h x →
          Σ[ u ∈ fst G ] isInKer f u × (¬ isInKer h u)
        adjust x v p q r = x X.· X.inv v ,
          (pres· (snd f) x (X.inv v) ∙ cong₂ V._·_ (sym p) (presinv (snd f) v) ∙ V.·InvR _) ,
          λ t → r (sym (pres· (snd h) x (X.inv v)
            ∙ cong (fst h x W.·_) (presinv (snd h) v ∙ cong W.inv q ∙ GroupTheory.inv1g Z)
            ∙ W.·IdR _) ∙ t)

    module Over (onto : isSurjective rise) (zero : W₁₂η ≡ 1π' 24) where
      f = iterate 22 10 3
      g = iterate 23 11 2
      abstract
        inject : isInjective E₁₂
        inject x q = T.rec (S.squash₂ _ _) (λ { (v , t) → sym t
          ∙ ZetaTail.Column.zero Twelve.Current.attaching 1 (first 20) zero v })
          (Twelve.Current.preimage (10 , refl) (9 , refl) x q)

        first-axis : T.∥ Σ[ x ∈ fst A₁₁ ] isInKer f x × (¬ isInKer H₁₁ x) ∥₁
        first-axis = T.rec T.squash₁ (λ { (x , q) → T.map
          (λ { (a , p) → Subtract.adjust f H₁₁ x (fst (iterate 18 6 4) a) p
            (Ten.suspends (fst (iterate 18 6 3) a))
            (λ t → snotz (C.detect 1 (GroupStr.·IdR (snd Ten.Z) _ ∙ sym q ∙ t))) })
          (onto (fst f x)) }) (Ten.exact-P C.generator ZetaTail.ten-square)

        second-axis : T.∥ Σ[ y ∈ fst A₁₂ ] isInKer g y × (¬ isInKer H₁₂ y) ∥₁
        second-axis = T.rec T.squash₁ (λ { (y , q) → T.map
          (λ { (a , p) → Subtract.adjust g H₁₂ y (fst (iterate 18 6 5) a) p
            (Eleven.suspends (fst (iterate 18 6 4) a))
            (λ t → snotz (D.detect 1 (GroupStr.·IdR (snd Eleven.Z) _ ∙ sym q ∙ t))) })
          (onto (fst g y)) }) (Eleven.exact-P D.generator ZetaTail.eleven-square)

        impossible : Empty.⊥
        impossible = T.rec2 Empty.isProp⊥ (λ { (x , p , u) (y , q , v) →
          let a = only (fst E₁₂ (fst E₁₁ x)) p
                    (λ t → u (cong (fst H₁₁) (eleven-mono x (inject _ t)) ∙ pres1 (snd H₁₁)))
              b = only (fst E₁₂ y) q (λ t → v (cong (fst H₁₂) (inject y t) ∙ pres1 (snd H₁₂)))
          in v (cong (fst H₁₂) (isInjective→isMono E₁₂ inject {y} {fst E₁₁ x} (b ∙ sym a))
            ∙ Eleven.suspends x) }) first-axis second-axis

  abstract
    criterion : isSurjective rise ≡ Nonzero
    criterion = hPropExt (isPropIsSurjective rise) (isPropΠ λ _ → Empty.isProp⊥)
      Over.impossible With.onto

-- Once the Whitehead obstruction is nonzero, the map from S⁷
-- is an equivalence. Desuspension to S⁵ then suffices for vanishing.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open Diagram using (Stable)
open Bounds using (Nonzero)
import TwelfthStabilization as St
open Middle using (A₇)
open AtSix using () renaming (A to A₅; double to E²)
private module A = GroupStr (snd A₇)

LowZero = (x : fst A₅) → isInKer E² x
Goals = LowZero × Nonzero

opaque
  seven-zero : LowZero → isContr (fst A₇)
  seven-zero z = A.1g , λ x → T.rec (A.is-set _ _)
    (λ { (u , p) → sym (z u) ∙ p }) (AtSeven.onto x)

  sufficient : Goals → isContr (fst Stable)
  sufficient (z , nz) =
    isOfHLevelRespectEquiv 0 (fst (St.With.equivalence nz)) (seven-zero z)

  necessary : isContr (fst Stable) → Goals
  necessary c = (λ x → St.injective (fst E² x) (isContr→isProp c _ _)) ,
    transport Obstruction.criterion (λ x → T.∣ A.1g , isContr→isProp c _ x ∣₁)

-- The equivalent test using the group on S⁷. Here W₁₂η is the
-- Whitehead square of S¹² composed with the generator η₂₃.
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Foundations.HLevels using (isPropΠ; isProp×)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π')

opaque
  criterion : isContr (π' 26 (S₊∙ 14)) ≡ (isContr (π' 19 (S₊∙ 7)) × Nonzero)
  criterion = hPropExt {A = isContr (fst Stable)} {B = isContr (fst A₇) × Nonzero}
    isPropIsContr (isProp× isPropIsContr (isPropΠ λ _ → Empty.isProp⊥))
    (λ c → seven-zero (fst (necessary c)) , snd (necessary c))
    (λ { (c , nz) → sufficient ((λ x → isContr→isProp c (fst E² x) A.1g) , nz) })
