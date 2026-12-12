{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module UnstableInvolution where

-- The two elements killed by doubling in a cyclic group of order 24.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.Data.Bool.Base using (Bool; true; false; Bool→Type; _or_; not)
open import Cubical.Data.Nat using (ℕ; _·_; _≡ᵇ_; ≡→≡ᵇ; ≡ᵇ→≡)
open import Cubical.Data.Nat.Mod using (_mod_)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr; map)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Residues using (each; reduce)

private
  valid : ℕ → Bool
  valid i = (i ≡ᵇ 0) or (i ≡ᵇ 12) or not (((2 · i) mod 24) ≡ᵇ 0)

  select : (a b c : Bool) → Bool→Type (a or b or not c) →
    Bool→Type c → Bool→Type a ⊎ Bool→Type b
  select true _ _ _ _ = inl tt
  select false true _ _ _ = inr tt
  select false false false _ ()
  select false false true () _

  C = ℤGroup/ 24

  abstract
    classify : (z : Fin 24) → pos 2 ℤ[ C ]· z ≡ (0 , tt) →
      (z ≡ (0 , tt)) ⊎ (z ≡ (12 , tt))
    classify z h = map
      (λ p → toℕ-injective {k = 24} (≡ᵇ→≡ {m = fst z} {n = 0} p))
      (λ p → toℕ-injective {k = 24} (≡ᵇ→≡ {m = fst z} {n = 12} p))
      (select (fst z ≡ᵇ 0) (fst z ≡ᵇ 12) (((2 · fst z) mod 24) ≡ᵇ 0)
        (each 24 valid tt z) (≡→≡ᵇ (sym (reduce 23 z 2) ∙ cong fst h)))

  module At {G : Group₀} (e : GroupEquiv C G) where
    module A = GroupStr (snd G)
    q = GroupEquiv→GroupHom (invGroupEquiv e)
    half = fst (fst e) (12 , tt)

    alternatives : (x : fst G) → pos 2 ℤ[ G ]· x ≡ A.1g → (x ≡ A.1g) ⊎ (x ≡ half)
    alternatives x h = map
      (λ p → sym (secEq (fst e) x) ∙ cong (fst (fst e)) p ∙ IsGroupHom.pres1 (snd e))
      (λ p → sym (secEq (fst e) x) ∙ cong (fst (fst e)) p)
      (classify (fst q x) (sym (homPresℤ· q x (pos 2)) ∙ cong (fst q) h
        ∙ IsGroupHom.pres1 (snd q)))

abstract
  unique : {G : Group₀} → GroupEquiv (ℤGroup/ 24) G → (x y : fst G) →
    ¬ (x ≡ GroupStr.1g (snd G)) →
    pos 2 ℤ[ G ]· x ≡ GroupStr.1g (snd G) →
    pos 2 ℤ[ G ]· y ≡ GroupStr.1g (snd G) →
    (y ≡ GroupStr.1g (snd G)) ⊎ (y ≡ x)
  unique e x y nz p q with At.alternatives e x p
  ... | inl z = Empty.rec (nz z)
  ... | inr h = map (λ t → t) (λ t → t ∙ sym h) (At.alternatives e y q)
