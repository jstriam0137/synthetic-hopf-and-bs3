{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MarkedDyadicSubgroup where

-- An element of exact order 2ʳ supplies coordinates on the entire
-- 2ʳ-torsion in a merely cyclic group. The ambient generator is
-- eliminated only when proving the order bound.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.FiniteFamilyBound using (Bound; isPropBound)
open import StemThree.BoundTransfers using (fin-bound; equivalence-bound)
open import DyadicPowers using (dyadic; natural; size)
open import CyclicDyadic using (module Powers)
import DyadicCyclicChart
import CyclicSubgroupChart

module At {G : Group₀} (c : Comm G) (r m a n : ℕ)
  (power : size (suc r) ≡ 2 + m) (total : (2 + m) · suc a ≡ suc n)
  (cyclic : T.∥ GroupEquiv (ℤGroup/ suc n) G ∥₁)
  (x : fst G) (order : dyadic G (suc r) x ≡ GroupStr.1g (snd G))
  (live : ¬ (dyadic G r x ≡ GroupStr.1g (snd G))) where
  module D = Torsion G c (2 + m)

  private
    module A = DyadicCyclicChart.Along r m power
    inclusion : GroupHom D.group G
    inclusion = fst , makeIsGroupHom λ _ _ → refl
    abstract
      small : Bound (2 + m) (fst D.group)
      small = T.rec (isPropBound _ _) (λ e →
        equivalence-bound (fst (CyclicSubgroupChart.At.chart c m a n total e))
          (fin-bound (2 + m))) cyclic
    y : fst D.group
    y = x , cong (λ j → pos j ℤ[ G ]· x) (sym power) ∙ Powers.read G (suc r) x ∙ order
    module M = A.Given {G = D.group} small y
      (kerGroup≡ D.scale (natural inclusion (suc r) y ∙ order))
      (λ h → live (sym (natural inclusion r y) ∙ cong fst h))

  chart : GroupEquiv (ℤGroup/ (2 + m)) D.group
  chart = M.chart

  marked : fst (fst (fst chart) fone) ≡ x
  marked = cong fst M.first
