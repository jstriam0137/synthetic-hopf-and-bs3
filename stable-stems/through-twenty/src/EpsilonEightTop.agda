{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EpsilonEightTop where

-- For t extending ν₁₁ across η₁₄, E²e · E²t contracts on the bottom
-- for every e in π₁₁(S³). Choose a compatible top-cell map in the
-- finite group π₁₈(S⁵), multiplying by three to remove odd torsion.

private module EightThreeKernel where
  -- For every class in π₁₁(S³), the product with ν₁₁ dies upon
  -- double suspension. The integral kernel comparison in stem eleven
  -- permits reversing the product only after reaching S¹³.

  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  import Cubical.HITs.SetTruncation as ST

  private module EightThreeInterchange where
    -- Compare the two composites in stem eleven after stabilizing on S¹³.
    open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
    open import SuspensionComposition using (S; iterate; raise; module Post; module Along)
    open import ReadSuspensions using (on-map)
    open import JoinInterchange using (normalize-many)
    import GradedInterchange as Sign
    open ST using (∣_∣₂)

    module At (a : S 6 →∙ S 3) where
      module Swap (g : S 15 →∙ S 7) = Sign.Square.Raised 6 3 15 7 a g refl refl refl refl
        (fst (Along.ordinary 6 3 16 a)) (fst (Along.ordinary 6 3 8 a)) refl refl
        (normalize-many 6 3 17 a) (normalize-many 6 3 9 a)
      post = π'∘∙Hom 23 (raise 6 3 9 a)

      abstract
        sign : (g : S 10 →∙ S 2) →
          fst (iterate 13 2 10) ∣ g ∘∙ raise 6 3 7 a ∣₂ ≡
          fst post (fst (iterate 10 2 13) ∣ g ∣₂)
        sign g = Post.natural 13 10 2 g 10 ∣ raise 6 3 7 a ∣₂
          ∙ cong (fst (π'∘∙Hom 23 (raise 10 2 10 g))) (on-map 13 10 10 (raise 6 3 7 a))
          ∙ Swap.positive (raise 10 2 5 g) 132 refl
          ∙ cong (fst post) (sym (on-map 10 2 13 g))

  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Group.Base using (1π')
  open import LowProducts using (ν)
  open import SuspensionComposition using (iterate; raise; module Post)
  open import HopfWitnesses using () renaming (ν to ν₄)
  import NuEightAction
  import ElevenOrderEight

  open ST using (∣_∣₂)

  private
    module A = EightThreeInterchange.At ν₄

  abstract
    suspended : (g : S₊∙ 11 →∙ S₊∙ 3) →
      ∣ raise 10 2 2 g ∘∙ ν 8 ∣₂ ≡ 1π' 16
    suspended g = sym (Post.natural 13 10 2 g 2 ∣ ν 6 ∣₂)
      ∙ ElevenOrderEight.reflect ∣ g ∘∙ ν 6 ∣₂
        (A.sign g ∙ NuEightAction.Nine.suspended 6 (ν 2) (fst (iterate 10 2 7) ∣ g ∣₂))

private module SuspendedTopLift where
  -- A doubly suspended extension vanishing on the bottom has a
  -- specified top-cell lift as soon as the relevant two sphere groups
  -- are finite and the group at the top is ordered.

  open import Cubical.Data.FinSet.Base using (isFinSet)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Morphisms

  private module FiniteExactLift where
    -- For a finite source with ordered elements it is enough to have
    -- a finite preceding term in an exact sequence. The group at the
    -- right can have an undecidable equality relation.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; invEq; secEq)
    open import Cubical.Data.Nat.Base using (ℕ)
    open import Cubical.Data.Fin.Base using (Fin; any?)
    open import Cubical.Data.Fin.Properties using (discreteFin)
    open import Cubical.Data.SumFin.Properties using (SumFin≃Fin)
    open import Cubical.Relation.Nullary using (Dec; yes; no; EquivPresDiscrete; isPropDec)
    import Cubical.Data.Empty as ⊥
    open import Cubical.Algebra.Group.Exact using (IsExact; im∈ker; ker∈im)
    import FiniteKernelComparison as Scan

    module At {K G X : Group₀} {m : ℕ} (i : GroupHom K G) (q : GroupHom G X)
      (exact : IsExact i q) (finite : isFinSet (fst K)) (table : Fin m ≃ fst G) where

      module AtValue (x : fst X) (p : isInIm q x) where
        private
          module B = GroupStr (snd X)
          hit : (y : fst G) → Dec (fst q y ≡ x)
          hit y = T.rec2 (isPropDec (B.is-set _ _)) (λ { e (z , a) →
            subst (λ u → Dec (fst q y ≡ u)) a
              (Scan.Along.compare i q (λ v → im∈ker (exact _) T.∣ v , refl ∣₁)
                (λ v → ker∈im (exact v)) (fst finite) (compEquiv (invEquiv (SumFin≃Fin _)) (invEquiv e)) (EquivPresDiscrete table discreteFin) y z) }) (snd finite) p

        abstract
          recover : Σ[ y ∈ fst G ] fst q y ≡ x
          recover with any? {n = m} {P = λ j → fst q (fst table j) ≡ x} (λ j → hit (fst table j))
          ... | yes (j , r) = fst table j , r
          ... | no h = ⊥.rec (T.rec ⊥.isProp⊥ (λ { (z , s) →
            h (invEq table z , cong (fst q) (secEq table z) ∙ s) }) p)

  open import Cubical.Foundations.Prelude hiding (lift)
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; invEq; retEq; secEq)
  open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
  open import Cubical.Data.Nat.Base using (ℕ; suc)
  open import Cubical.Data.Fin.Base using (Fin)
  open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet)
  open import Cubical.HITs.Susp using (ΩSuspAdjointIso)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv)
  open import Cubical.Algebra.Group.Exact using (ker∈im)
  open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
  open import SuspendedCofiber using (module Additivity; module Exactness)
  open SuspendedCofiber.Adjunction
  import Puppe
  open ST using (∣_∣₂)

  import LowMooreAdjoint as Single
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import Cubical.Data.Int.Base using (pos)
  open import ThreeByThree using (send; Period)

  module Read (Y : Pointed₀) where
    module L = Puppe.Loops (Ω Y)

    table : (m : ℕ) → GroupEquiv (L.H (S₊∙ (suc m))) (π'Gr (suc (suc m)) Y)
    table m = compEquiv (isoToEquiv (ST.setTruncIso (ΩSuspAdjointIso {A = S₊∙ (suc m)} {B = Ω Y})))
      (isoToEquiv (ST.setTruncIso (ΩSuspAdjointIso {A = S₊∙ (suc (suc m))} {B = Y}))) ,
      snd (compGroupHom (Additivity.start m (Ω Y)) (Additivity.raise 2 m Y))

    read : {A : Pointed₀} {m : ℕ} (a : A →∙ S₊∙ (suc m)) →
      GroupHom (π'Gr (suc (suc m)) Y) (L.H A)
    read {m = m} a = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv (table m))) (L.pull a)

    abstract
      reads : {A : Pointed₀} {m : ℕ} (a : A →∙ S₊∙ (suc m))
        (v : S₊∙ (suc (suc (suc m))) →∙ Y) →
        fst (read a) ∣ v ∣₂ ≡ ∣ Iso.inv (adj 2 {A} {Y}) (v ∘∙ up∙ 2 a) ∣₂
      reads {A} {m} a v = cong (fst (L.pull a))
        (cong (invEq (fst (table m))) (cong ∣_∣₂ (sym (Iso.sec (adj 2 {S₊∙ (suc m)} {Y}) v)))
          ∙ retEq (fst (table m)) ∣ Iso.inv (adj 2 {S₊∙ (suc m)} {Y}) v ∣₂)
        ∙ cong ∣_∣₂ (sym (lower-natural 2 {A} {S₊∙ (suc m)} {Y} v a))

  module At {m n h : ℕ} (d : S₊∙ (suc m) →∙ S₊∙ (suc n)) (Y : Pointed₀)
    (finite : isFinSet (π' (suc (suc (suc (suc n)))) Y))
    (ordered : Fin h ≃ π' (suc (suc (suc (suc m)))) Y) where
    module C = PointedArrow d
    open Read Y
    p = connecting∙ (fst d)
    module P = L.Sequence d
    private
      module A = FiniteExactLift.At P.suspended P.collapse P.at-top
        (EquivPresIsFinSet (invEquiv (fst (table (suc n)))) finite)
        (compEquiv ordered (invEquiv (fst (table (suc m)))))
      F = table (suc m)

    abstract
      lift : (x : fst (L.H C.Cofiber)) → isInKer P.restrict x →
        Σ[ v ∈ π' (suc (suc (suc (suc m)))) Y ] fst (read p) v ≡ x
      lift x r = let z , u = A.AtValue.recover x (ker∈im (P.at-cone x) r)
        in fst (fst F) z , cong (fst P.collapse) (retEq (fst F) z) ∙ u

    module For {k : ℕ} (e : S₊∙ (suc (suc (suc k))) →∙ Y) (t : C.Cofiber →∙ S₊∙ (suc k))
      (two : Period 2 (π'Gr (suc (suc k)) Y) ∣ e ∣₂)
      (bottom : ∣ (e ∘∙ up∙ 2 t) ∘∙ up∙ 2 C.quotient ∣₂ ≡ ∣ const∙ _ _ ∣₂) where
      private
        a = adj 2 {C.Cofiber} {Y}
        f = e ∘∙ up∙ 2 t
        x = ∣ Iso.inv a f ∣₂
        l = lift x (Single.null f C.quotient bottom)
        G = π'Gr (suc (suc (suc m))) Y
        H = L.H C.Cofiber
        module Z = GroupStr (snd H)

        abstract
          fixed : pos 3 ℤ[ H ]· x ≡ x
          fixed = cong (x Z.·_) (cong (pos 2 ℤ[ H ]·_) (sym (reads t e))
            ∙ send {n = 2} (read t) _ two) ∙ Z.·IdR x

      unscaled : fst G
      unscaled = fst l

      chosen : fst G
      chosen = pos 3 ℤ[ G ]· unscaled

      abstract
        represents : (u : S₊∙ (suc (suc (suc (suc m)))) →∙ Y) → ∣ u ∣₂ ≡ chosen →
          ∣ u ∘∙ up∙ 2 p ∣₂ ≡ ∣ f ∣₂
        represents u r =
          cong ∣_∣₂ (sym (Iso.sec a _)) ∙ cong (ST.map (Iso.fun a))
            (sym (reads p u) ∙ cong (fst (read p)) r ∙ homPresℤ· (read p) (fst l) (pos 3)
              ∙ cong (pos 3 ℤ[ H ]·_) (snd l) ∙ fixed)
            ∙ cong ∣_∣₂ (Iso.sec a f)

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; invEquiv; compEquiv; idEquiv; _≃_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (≃-×; _×_)
open import Cubical.Data.Fin using (Fin; factorEquiv; fzero; fone)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import ThreeByThree using (send; Period)
open import SuspendedCofiber using (module Adjunction)
open Adjunction using (up∙; up∙-composition; up)
open import LowProducts using (ν; η)
open import SuspensionComposition using (iterate; raise; module Post)
open import JoinInterchange using (normalize-many)
open ST using (∣_∣₂)
open IsGroupHom

open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import StemSeven.Cyclic120 using (module Chart)
open import OddSphereFiniteness using (module Odd)
import LowClassification as Low

import ThirteenBottomComplete as Five

import ThirteenFive

d = η 11
module C = PointedArrow d
E = raise 10 2 2
private
  table : Fin 12 ≃ fst ThirteenFive.A
  table = compEquiv (invEquiv (factorEquiv {6} {2}))
    (compEquiv (≃-× (invEquiv (factorEquiv {3} {2})) (idEquiv _)) (fst Five.eighteen-five))

module Decide = SuspendedTopLift.At d (S₊∙ 5) (Odd.finite 1 11) table

module For (e : S₊∙ 11 →∙ S₊∙ 3) (t : C.Cofiber →∙ S₊∙ 11)
    (r : t ∘∙ C.quotient ≡ ν 6) where
  private
    abstract
      bottom : ∣ (E e ∘∙ up∙ 2 t) ∘∙ up∙ 2 C.quotient ∣₂ ≡ 1π' 16
      bottom = cong ∣_∣₂ (∘∙-assoc (E e) (up∙ 2 t) (up∙ 2 C.quotient) ∙
        cong (E e ∘∙_) (sym (up∙-composition 2 t C.quotient)
          ∙ cong (up∙ 2) r ∙ normalize-many 13 10 2 (ν 6)))
        ∙ EightThreeKernel.suspended e

  module At = Decide.For (E e) t (Chart.period 1 _ Low.thirteen-five ∣ E e ∣₂) bottom
  open At public using (chosen; unscaled; represents)
