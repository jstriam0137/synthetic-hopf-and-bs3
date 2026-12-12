{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.TripleEight where

-- A cyclicity result just on the image of tripling. No assertion
-- about the 3-primary subgroup is needed to apply it.
open import Cubical.Foundations.Prelude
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
open import StemThree.FiniteFamilyBound using (ImageBound; Labels)
open import StemThree.TwoPrimaryReadout using (multiply)
import StemThree.CyclicPower as Power

triple : (G : Group₀) → ((x y : fst G) →
  GroupStr._·_ (snd G) x y ≡ GroupStr._·_ (snd G) y x) → GroupHom G G
triple G comm = (pos 3 ℤ[ G ]·_) , makeIsGroupHom (ℤ·isHom (pos 3) (Group→AbGroup G comm))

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
  (bound : ImageBound 8 (pos 3 ℤ[ G ]·_)) where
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

    elem : Fin 8 → fst G
    elem i = pos (fst i) ℤ[ G ]· x
    commute : (i : Fin 8) → pos 3 ℤ[ G ]· elem i ≡ map i
    commute i = sym (multiply G x 3 (fst i)) ∙ cong (λ n → pos n ℤ[ G ]· x) (·-comm 3 (fst i))
      ∙ multiply G x (fst i) 3

    module At (v : fst G) where
      Goal = Σ[ i ∈ Fin 8 ] pos 3 ℤ[ G ]· v ≡ map i
      family : Fin 9 → fst G
      family (0 , _) = v
      family (suc k , u) = elem (k , u)
      entry : Fin 9 → fst G
      entry j = pos 3 ℤ[ G ]· family j

      collision : (i j : Fin 9) → ¬ i ≡ j → entry i ≡ entry j → Goal
      collision (0 , _) (0 , _) ne p = Empty.rec (ne (toℕ-injective {k = 9} refl))
      collision (0 , _) (suc j , u) _ p = (j , u) , p ∙ commute (j , u)
      collision (suc i , u) (0 , _) _ p = (i , u) , sym p ∙ commute (i , u)
      collision (suc i , u) (suc j , t) ne p = Empty.rec
        (ne (cong fsuc (isInjective→isMono hom mono {x = (i , u)} {y = (j , t)}
          (sym (commute (i , u)) ∙ p ∙ commute (j , t)))))

      solve : Labels 8 entry → Goal
      solve (label , control) = let i , j , diff , eq = pigeonhole-special label
        in collision i j diff (control i j eq)

  abstract
    cyclic : (v : fst G) → PT.∥ Σ[ i ∈ Fin 8 ] pos 3 ℤ[ G ]· v ≡ pos (fst i) ℤ[ G ]· y ∥₁
    cyclic v = PT.map (At.solve v) (bound 9 (At.family v))
