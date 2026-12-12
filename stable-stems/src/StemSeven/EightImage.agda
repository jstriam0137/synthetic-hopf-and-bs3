{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.EightImage where

-- Exploit the eight elements in the kernel of multiplication by 8.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
import StemSeven.CompressRows as Rows
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Nat.Properties using (·-comm)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; fsuc; toℕ-injective)
open import Cubical.Data.Fin.Properties using (pigeonhole-special)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono; makeIsGroupHom)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import Cubical.Algebra.AbGroup.Properties using (ℤ·isHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.FiniteFamilyBound using (Bound; ImageBound; Labels)
open import StemThree.TwoPrimaryReadout using (multiply)
import StemThree.CyclicPower as Power

private
  test : (i : Fin 8) → (i ≡ (0 , tt)) ⊎
    (Σ[ k ∈ ℕ ] pos k ℤ[ ℤGroup/ 8 ]· i ≡ (4 , tt))
  test (0 , _) = inl (toℕ-injective {k = 8} refl)
  test (1 , _) = inr (4 , toℕ-injective {k = 8} refl)
  test (2 , _) = inr (2 , toℕ-injective {k = 8} refl)
  test (3 , _) = inr (4 , toℕ-injective {k = 8} refl)
  test (4 , _) = inr (1 , toℕ-injective {k = 8} refl)
  test (5 , _) = inr (4 , toℕ-injective {k = 8} refl)
  test (6 , _) = inr (2 , toℕ-injective {k = 8} refl)
  test (suc 6 , _) = inr (4 , toℕ-injective {k = 8} refl)
  test (suc (suc (suc (suc (suc (suc (suc (suc _))))))) , p) = Empty.rec p

module On (G : Group₀) (x : fst G)
  (period : pos 24 ℤ[ G ]· x ≡ GroupStr.1g (snd G))
  (nz : ¬ pos 12 ℤ[ G ]· x ≡ GroupStr.1g (snd G))
  (bound : Bound 24 (fst G)) where
  y = pos 3 ℤ[ G ]· x
  private
    module H = GroupStr (snd G)
    eight : pos 8 ℤ[ G ]· y ≡ H.1g
    eight = sym (multiply G x 8 3) ∙ period
    open Power.Generated G y 7 eight using (map; hom)

    mono : isInjective hom
    mono i p with test i
    ... | inl z = z
    ... | inr (k , eq) = Empty.rec (nz (multiply G x 4 3 ∙ sym (cong map eq)
      ∙ homPresℤ· hom i (pos k) ∙ cong (pos k ℤ[ G ]·_) p ∙ rUnitℤ· G (pos k)))


    kill : (j : Fin 8) → pos 8 ℤ[ G ]· map j ≡ H.1g
    kill j = sym (multiply G y 8 (fst j))
      ∙ cong (λ k → pos k ℤ[ G ]· y) (·-comm 8 (fst j)) ∙ multiply G y (fst j) 8
      ∙ cong (pos (fst j) ℤ[ G ]·_) eight ∙ rUnitℤ· G (pos (fst j))

  module Using (comm : (u v : fst G) → u H.· v ≡ v H.· u) where
    private
      read : fst G → fst G
      read = pos 8 ℤ[ G ]·_
      cancel : (v : fst G) (j : Fin 8) → read (v H.· map j) ≡ read v
      cancel v j = ℤ·isHom (pos 8) (Group→AbGroup G comm) v (map j)
        ∙ cong (read v H.·_) (kill j) ∙ H.·IdR _

      module At (l : ℕ) (f : Fin l → fst G) where
        code : Iso (Fin l × Fin 8) (Fin (Cubical.Data.Nat.Base._·_ l 8))
        code = Iso-Fin×Fin-Fin·
        pair : Fin l × Fin 8 → fst G
        pair (i , j) = f i H.· map j

        solve : Labels 24 (pair ∘ Iso.inv code) → Labels 3 (read ∘ f)
        solve (lab , eq) = Rows.For.three (read ∘ f) tags inj sound
          where
          tags : Fin l → Fin 8 → Fin 24
          tags i j = lab (Iso.fun code (i , j))
          same : (i j : Fin l) (a b : Fin 8) → tags i a ≡ tags j b →
            f i H.· map a ≡ f j H.· map b
          same i j a b e = cong pair (sym (Iso.ret code (i , a)))
            ∙ eq (Iso.fun code (i , a)) (Iso.fun code (j , b)) e
            ∙ cong pair (Iso.ret code (j , b))
          inj : (i : Fin l) (a b : Fin 8) → tags i a ≡ tags i b → a ≡ b
          inj i a b e = isInjective→isMono hom mono {x = a} {y = b}
            (GroupTheory.·CancelL G (f i) (same i i a b e))
          sound : (i j : Fin l) (a b : Fin 8) → tags i a ≡ tags j b → read (f i) ≡ read (f j)
          sound i j a b e = sym (cancel (f i) a) ∙ cong read (same i j a b e) ∙ cancel (f j) b

    abstract
      small : ImageBound 3 read
      small l f = PT.map (At.solve l f) (bound _ (At.pair l f ∘ Iso.inv (At.code l f)))
