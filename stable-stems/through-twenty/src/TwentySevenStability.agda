{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentySevenStability where

-- The three low binary subgroups are identified by stabilization
-- itself. A stable marking therefore fixes the actual integral
-- charts and their binary generators on all three spheres.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
open import DyadicScale using (doubles)

private module OrderEightComparison where
  -- A binary component of order at most eight maps equivalently to
  -- another such component once some image element has order eight.
  -- No choice of this element is retained in the comparison.
  open import Cubical.Data.Nat using (ℕ; _^_)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Fin.Base using (Fin)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.TorsionTransfer using (Comm; module Torsion)
  open import StemThree.FiniteFamilyBound using (Bound)
  open import StemThree.BoundExhaustion using (exhausts)
  open import ThreeByThree using (send; Period)
  open import BoundedSuspension using (Bounded)
  open import BinarySaturation using (Part)
  open import BinaryBounds using (Upper)
  open import BinarySaturatedMap using (Faithful)
  import BinaryInvolutions
  import DyadicRestriction
  import OrderEightLift

  Long : {G H : Group₀} → GroupHom G H → Type₀
  Long {G} {H} f = T.∥ Σ[ x ∈ fst G ] Period 8 H (fst f x) × (¬ Period 4 H (fst f x)) ∥₁

  module Along {G H : Group₀} (c : Comm G) (d : Comm H) (f : GroupHom G H)
    (small : Upper {G} 8 c) (finite : Bounded G)
    (bound : Bound 8 (Part H)) (long : Long f) where
    private
      module From (x : fst G) (order : Period 8 H (fst f x))
        (live : ¬ Period 4 H (fst f x)) where
        module L = OrderEightLift.Along c f small finite (fst f x) order live T.∣ x , refl ∣₁
        module V = BinaryInvolutions.Line {H} (fst f x) order live
        list : Fin 8 → Part H
        list i = fst V.hom i , T.∣ 3 , doubles H 3 _ ∙
          send {n = 8} (Torsion.scale H d (fst i)) (fst f x) order ∣₁
        abstract
          image : (y : Part H) → isInIm f (fst y)
          image y = T.map (λ { (i , t) → pos (fst i) ℤ[ G ]· x ,
            homPresℤ· f x (pos (fst i)) ∙ cong fst t })
            (exhausts bound list (λ {i} {j} p → snd V.family {i} {j} (cong fst p)) y)

    abstract
      faithful : Faithful f
      faithful k u t p = T.rec (GroupStr.is-set (snd G) _ _)
        (λ { (x , o , l) → From.L.faithful x o l k u t p }) long

      hit : (k : ℕ) (u : fst H) → Period (2 ^ k) H u → isInIm f u
      hit k u t = T.rec T.squash₁ (λ { (x , o , l) →
        From.image x o l (u , T.∣ k , doubles H k u ∙ t ∣₁) }) long

    module R = DyadicRestriction.At c d f faithful
    open R.With finite hit public using (step; natural)
    open R public using (mono)

open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat.Base using (ℕ)
open import SuspensionThrough using (split)
import IndexedSuspensions as I
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import OddSphereFiniteness using (module Odd)
open import KappaNuSquare using (X)
open import TwentySeventhLong using (A₉; c₉; up; up₈)
open import TwentyNinthFourth using (Fourth; high; long; order; exists)
open import TwentyEightNine using (pair; module High)
open import TwentyBinaryChart using (Chart; module P; module M)
import TwentyBinaryChart
import TwentyBinary
import TwentyMiddleSizes
import TwentySevenIntegral
module O = OrderEightComparison

c = π'-comm 64 {A = S₊∙ 46}

private
  abstract
    liftable : O.Long high
    liftable = T.map (λ { (v , t) → v , order _ t , long _ t }) exists

module Stable = O.Along c₉ c high TwentyMiddleSizes.nine
  (Odd.bounded 3 19) (TwentyBinary.upper 24) liftable
open Stable public using (faithful; hit) renaming (step to nine; natural to nine-β)
eight : (r : ℕ) → GroupEquiv (TwentyEightNine.FromEight.A.group r) (Stable.R.B.group r)
eight r = compGroupEquiv (High.step r) (nine r)

seven : (r : ℕ) → GroupEquiv (TwentyEightNine.FromSeven.A.group r) (Stable.R.B.group r)
seven r = compGroupEquiv (pair r) (nine r)

abstract
  seven-β : (r : ℕ) (u : fst (TwentyEightNine.FromSeven.A.group r)) →
    fst (fst (fst (seven r)) u) ≡ fst up (fst u)
  seven-β r u = sym (I.Classes.unpack 65 45 _ _ (split 26 6 2 37 (fst u)))

  eight-β : (r : ℕ) (u : fst (TwentyEightNine.FromEight.A.group r)) →
    fst (fst (fst (eight r)) u) ≡ fst up₈ (fst u)
  eight-β r u = sym (I.Classes.unpack 65 45 _ _ (split 27 7 1 37 (fst u)))

module With (e : Chart) where
  generator = fst P.put (fst (fst (fst e)) M.one)

  abstract
    fourth : Fourth generator
    fourth = sym (doubles X 2 _) ∙ TwentyBinaryChart.fourth e

  private
    y : fst (Stable.R.B.group 3)
    y = generator , order generator fourth

  v : fst A₉
  v = fst (invEq (fst (nine 3)) y)

  abstract
    reads : fst high v ≡ generator
    reads = cong fst (secEq (fst (nine 3)) y)

  module Charts = TwentySevenIntegral.With v (subst Fourth (sym reads) fourth)
  open Charts public using (suspend-seven; suspend-eight; module B)
    renaming (seven to twenty-seven-seven; eight to twenty-eight-eight; nine to twenty-nine-nine)

  abstract
    stable-seven : fst up B.generator ≡ generator
    stable-seven = B.marked-seven ∙ reads

    stable-eight : fst up₈ (fst (fst (fst B.eight) fone)) ≡ generator
    stable-eight = B.marked-eight ∙ reads

    stable-nine : fst high (fst (fst (fst B.nine) fone)) ≡ generator
    stable-nine = B.marked-nine ∙ reads
