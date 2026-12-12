{-# OPTIONS --safe --cubical --guardedness #-}
module StemSeven.FifteenIndex where

-- A subgroup of order n in a group bounded by 2n contains every square.
-- No commutativity, global enumeration of the ambient group, or choice
-- principle is needed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; invEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_; _·_; _≡ᵇ_)
open import Cubical.Data.Nat.Properties using (≡ᵇ→≡; ·-comm)
open import Cubical.Data.Nat.Mod using (_mod_; zero-charac-gen)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.Fin.Properties using (Iso-Fin⊎Fin-Fin+; pigeonhole-special)
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary.Base using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom; isMono; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.FiniteFamilyBound using (Bound; Labels)
open import StemThree.TwoPrimaryReadout using (multiply)
import StemThree.CyclicPower as Power
open import StemSeven.Residues using (each; reduce)

module Index (n : ℕ) (A B : Group₀) (a : Fin n ≃ fst A)
    (f : GroupHom A B) (mono : isMono f) (bound : Bound (n + n) (fst B)) where
  private
    module A = GroupStr (snd A)
    module B = GroupStr (snd B)
    open IsGroupHom
    h = fst f
    u = fst a
    m = n + n
    C = Fin n ⊎ Fin n
    encode : Iso C (Fin m)
    encode = Iso-Fin⊎Fin-Fin+ {n = n} {m = n}

    module At (x : fst B) where
      Hit = Σ[ z ∈ fst A ] h z ≡ x B.· x
      unique : isProp Hit
      unique p q = Σ≡Prop (λ _ → B.is-set _ _) (mono (snd p ∙ sym (snd q)))

      row : C → fst B
      row (inl i) = h (u i)
      row (inr i) = x B.· h (u i)

      family : Fin (suc m) → fst B
      family (0 , _) = x B.· x
      family (suc i , p) = row (Iso.inv encode (i , p))

      square : (z : fst A) → h z ≡ x → Hit
      square z p = z A.· z , pres· (snd f) z z ∙ cong₂ B._·_ p p

      cross : (i j : Fin n) → h (u i) ≡ x B.· h (u j) → Hit
      cross i j p = square (u i A.· A.inv (u j))
        (pres· (snd f) _ _ ∙ cong₂ B._·_ p (presinv (snd f) _)
         ∙ sym (B.·Assoc _ _ _) ∙ cong (x B.·_) (B.·InvR _) ∙ B.·IdR x)

      extra : (c : C) → row c ≡ x B.· x → Hit
      extra (inl i) p = u i , p
      extra (inr i) p = square (u i) (GroupTheory.·CancelL B x p)

      inject : (i j : Fin n) → h (u i) ≡ h (u j) → i ≡ j
      inject i j p = sym (retEq a i) ∙ cong (invEq a) (mono p) ∙ retEq a j

      rows : (i j : C) → ¬ i ≡ j → row i ≡ row j → Hit
      rows (inl i) (inl j) neq p = Empty.rec (neq (cong inl (inject i j p)))
      rows (inr i) (inr j) neq p = Empty.rec (neq (cong inr
        (inject i j (GroupTheory.·CancelL B x p))))
      rows (inl i) (inr j) _ p = cross i j p
      rows (inr i) (inl j) _ p = cross j i (sym p)

      collision : (i j : Fin (suc m)) → ¬ i ≡ j → family i ≡ family j → Hit
      collision (0 , _) (0 , _) neq _ = Empty.rec (neq (toℕ-injective {k = suc m} refl))
      collision (0 , _) (suc j , q) _ p = extra (Iso.inv encode (j , q)) (sym p)
      collision (suc i , r) (0 , _) _ p = extra (Iso.inv encode (i , r)) p
      collision (suc i , r) (suc j , q) neq p =
        rows (Iso.inv encode (i , r)) (Iso.inv encode (j , q))
          (λ e → neq (toℕ-injective {k = suc m} (cong suc (cong fst
            (sym (Iso.sec encode (i , r)) ∙ cong (Iso.fun encode) e ∙ Iso.sec encode (j , q)))))) p

      solve : Labels {l = suc m} m family → Hit
      solve (label , equal) = let i , j , neq , p = pigeonhole-special {n = m} label
        in collision i j neq (equal i j p)

  abstract
    doubles : (x : fst B) → Σ[ z ∈ fst A ] h z ≡ pos 2 ℤ[ B ]· x
    doubles x = fst hit , snd hit ∙ cong (x B.·_) (sym (B.·IdR x))
      where
      hit : At.Hit x
      hit = T.rec (At.unique x) (At.solve x) (bound (suc m) (At.family x))

private
  data Prime : Type₀ where
    p₃ p₅ : Prime

  target : Prime → Fin 15
  target p₃ = 5 , tt
  target p₅ = 3 , tt

  choose : ℕ → ℕ × Prime
  choose i with i mod 3 | i mod 5
  ... | 1 | _ = 5 , p₃
  ... | 2 | _ = 10 , p₃
  ... | _ | 1 = 3 , p₅
  ... | _ | 2 = 9 , p₅
  ... | _ | 3 = 6 , p₅
  ... | _ | _ = 12 , p₅

  ok : ℕ → Bool
  ok i = ((fst (choose (suc i)) · suc i) mod 15) ≡ᵇ fst (target (snd (choose (suc i))))

  abstract
    test : (i : Fin 14) → pos (fst (choose (suc (fst i)))) ℤ[ ℤGroup/ 15 ]·
      (suc (fst i) , snd i) ≡ target (snd (choose (suc (fst i))))
    test i = toℕ-injective {k = 15}
      (reduce 14 (suc (fst i) , snd i) (fst (choose (suc (fst i))))
      ∙ ≡ᵇ→≡ (each 14 ok tt i))

    period : (i : Fin 15) → pos 15 ℤ[ ℤGroup/ 15 ]· i ≡ (0 , tt)
    period i = toℕ-injective {k = 15} (reduce 14 i 15
      ∙ cong (_mod 15) (·-comm 15 (fst i)) ∙ zero-charac-gen 15 (fst i))

module Order15 (B : Group₀) (y : fst B)
  (p : pos 15 ℤ[ B ]· y ≡ GroupStr.1g (snd B))
  (three : ¬ pos 5 ℤ[ B ]· y ≡ GroupStr.1g (snd B))
  (five : ¬ pos 3 ℤ[ B ]· y ≡ GroupStr.1g (snd B)) where
  private
    module B = GroupStr (snd B)
    open Power.Generated B y 14 p using (map; hom)

    nz : (r : Prime) → ¬ map (target r) ≡ B.1g
    nz p₃ = three
    nz p₅ = five

    inject : isInjective hom
    inject (0 , _) _ = toℕ-injective {k = 15} refl
    inject (suc i , r) q = Empty.rec (nz (snd (choose (suc i)))
      (sym (cong map (test (i , r))) ∙ homPresℤ· hom (suc i , r) (pos (fst (choose (suc i))))
       ∙ cong (pos (fst (choose (suc i))) ℤ[ B ]·_) q ∙ rUnitℤ· B (pos (fst (choose (suc i))))))

  abstract
    mono : isMono hom
    mono = isInjective→isMono hom inject

    annihilates : (i : Fin 15) → pos 15 ℤ[ B ]· map i ≡ B.1g
    annihilates i = sym (homPresℤ· hom i (pos 15)) ∙ cong map (period i)

module _ (B : Group₀) (bound : Bound 30 (fst B)) (y : fst B)
  (p : pos 15 ℤ[ B ]· y ≡ GroupStr.1g (snd B))
  (three : ¬ pos 5 ℤ[ B ]· y ≡ GroupStr.1g (snd B))
  (five : ¬ pos 3 ℤ[ B ]· y ≡ GroupStr.1g (snd B)) where
  private
    module B = GroupStr (snd B)
    open Power.Generated B y 14 p using (hom)
    open Order15 B y p three five using (mono; annihilates)
  abstract
    doubles : (x : fst B) → Σ[ i ∈ Fin 15 ] pos (fst i) ℤ[ B ]· y ≡ pos 2 ℤ[ B ]· x
    doubles = Index.doubles 15 (ℤGroup/ 15) B (idEquiv _) hom mono bound

    exponent : (x : fst B) → pos 30 ℤ[ B ]· x ≡ B.1g
    exponent x = multiply B x 15 2 ∙ cong (pos 15 ℤ[ B ]·_) (sym (snd (doubles x)))
      ∙ annihilates (fst (doubles x))
