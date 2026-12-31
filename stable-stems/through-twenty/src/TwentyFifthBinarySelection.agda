{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyFifthBinarySelection where

-- The suspension family gives a table of the dyadic subgroup,
-- hence a selected basis and an actual desuspension of each element.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import BinaryBounds using (Upper)
open import FiniteKernelLift using (Family)

private module BinaryImageSection where
  -- A finite family in the source whose size reaches the product
  -- of the two bounds selects actual lifts for the entire binary
  -- subgroup in the target. Neither bound needs a chosen enumeration.
  open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
  open import Cubical.Data.Nat using (ℕ; _^_; _·_)
  open import Cubical.Data.Fin.Base using (Fin)
  open import Cubical.Relation.Nullary using (Discrete)
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import StemThree.FiniteFamilyBound using (Bound)
  open import StemThree.BoundExhaustion using (finite-equivalence; exhausts)
  open import ThreeByThree using (send; Period)
  open import KernelLabels using (restricted)
  open import BinarySaturation using (Part)
  open import DyadicScale using (doubles)
  import BinarySaturation
  import FibreSelection

  module Along {G H : Group₀} (c : Comm G) (d : Comm H) (f : GroupHom G H)
    (r n m : ℕ) (u : Family (n · m) (fst (Torsion.group G c (2 ^ r))))
    (k : Bound n (Ker (restricted c f r))) (test : Discrete (fst H)) where
    module A = Torsion G c (2 ^ r)
    module B = Torsion H d (2 ^ r)
    private
      module Scan = FibreSelection.At (restricted c f r)
      abstract
        entries : Scan.Sublist n m u
        entries = Scan.choose n m k u (λ _ _ → test _ _)

    point : Fin m → fst A.group
    point i = fst u (fst entries i)

    values : Fin m → fst B.group
    values i = fst f (fst (point i)) , send {n = 2 ^ r} f _ (snd (point i))

    module Full (b : Upper {H} m d) where
      private
        vector : Fin m → Part H
        vector i = fst (values i) , T.∣ r , doubles H r _ ∙ snd (values i) ∣₁

      abstract
        equiv : Fin m ≃ fst B.group
        equiv = values , finite-equivalence (GroupStr.is-set (snd B.group)) (b r) values
          (λ {i} {j} t → snd entries i j (cong fst t))

        period : (s : ℕ) (x : fst H) → Period (2 ^ s) H x → Period (2 ^ r) H x
        period s x t = T.rec (GroupStr.is-set (snd H) _ _) (λ { (i , p) →
          subst (Period (2 ^ r) H) (cong fst p) (snd (values i)) })
          (exhausts (BinarySaturation.At.bound d m b) vector
            (λ {i} {j} q → snd entries i j (cong fst q)) (x , T.∣ s , doubles H s x ∙ t ∣₁))

        section : (x : fst B.group) → Σ[ y ∈ fst A.group ] fst f (fst y) ≡ fst x
        section x = point (invEq equiv x) , cong fst (secEq equiv x)

open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; invEq; retEq)
open import Cubical.Data.Nat using (ℕ; _^_)
open import Cubical.Data.Fin using (Fin; factorEquiv)
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
open import Cubical.Data.Sigma using (≃-×)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import StemThree.FiniteFamilyBound using (isPropBound)
open import BinaryFlagChart using (Triple)
open import ThreeByThree using (Period)
open import OddSphereFiniteness using (module Odd)
open import FiveJames using (extension)
open import SplitKernel using (Klein)
open import TwentyFourthBottom

import OrderedBinaryBasis
open import Cubical.Relation.Nullary using (¬_)
import TwentyFourthLower as Read

private
  module A = Torsion A₄ c₄ 2
  module B = Torsion A₅ c₅ 2
Binary = B.group
module With (e : GroupEquiv Klein A₃) where
  private
    module V = Given e
    pair : Fin 64 ≃ fst A₄
    pair = compEquiv (invEquiv (factorEquiv {16} {4}))
      (compEquiv (≃-× (OrderedBinaryBasis.positions 3) (OrderedBinaryBasis.positions 1)) (fst V.q))

    abstract
      family : Family 64 (fst A.group)
      family = (λ i → fst pair i , V.two (fst pair i)) , λ {i} {j} t →
        sym (retEq pair i) ∙ cong (invEq pair) (cong fst t) ∙ retEq pair j

      bound : Read.Kernel.BoundAt 8
      bound r = T.rec (isPropBound _ _) (λ { (h , p) → Read.On.From.bound h p e r }) extension

      comm : Comm Binary
      comm x y = kerGroup≡ B.scale (c₅ (fst x) (fst y))

      two : (x : fst Binary) → Period 2 Binary x
      two x = kerGroup≡ B.scale (snd x)

  module At (b : Upper {A₅} 8 c₅) where
    module Selection = BinaryImageSection.Along.Full c₄ c₅ E₄ 1 8 8 family (bound 1)
      (isFinSet→Discrete (Odd.finite 1 19)) b

    module Mark (v : fst Binary) (live : ¬ (v ≡ GroupStr.1g (snd Binary))) =
      OrderedBinaryBasis.From comm two 2 Selection.equiv v live

    abstract
      chart : GroupEquiv Triple Binary
      chart = OrderedBinaryBasis.At.chart comm two 2 Selection.equiv

      period : (r : ℕ) (x : fst A₅) → Period (2 ^ r) A₅ x → Period 2 A₅ x
      period = Selection.period

      section : (x : fst Binary) → Σ[ y ∈ fst A₄ ] fst E₄ y ≡ fst x
      section x = fst (fst (Selection.section x)) , snd (Selection.section x)
