{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ThreeResidues where

-- An integral cyclic coordinate gives exactly three possible
-- representatives after reduction. The proof includes negative inputs.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
import Cubical.Data.Int as Z
open import Cubical.Data.Int using (ℤ; pos; negsuc; _·_; _+_; -_; -Cancel)
open import Cubical.Data.Nat using (suc)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StemThree.CyclicCoordinateBound using (modulo; modulo-zero-multiple)
import Cubical.Data.Empty as Empty

module For (A : Group₀) (e : GroupEquiv A ℤGroup) where
  private
    module H = GroupStr (snd A)
    module R = GroupStr (snd (ℤGroup/ 3))
    r = modulo 2
    d = GroupEquiv→GroupHom e
    t = compGroupHom d r
    open IsGroupHom

  Same : fst A → fst A → Type₀
  Same v w = Σ[ y ∈ fst A ] v ≡ w H.· (y H.· (y H.· y))

  abstract
    equal : (v w : fst A) → fst t v ≡ fst t w → Same v w
    equal v w p = y , (sym (retEq (fst e) v) ∙ cong (invEq (fst e)) (sym readout) ∙ retEq (fst e) (w H.· (y H.· (y H.· y))))
      where
      z : ℤ
      z = (- fst d w) + fst d v
      null : isInKer r z
      null = pres· (snd r) (- fst d w) (fst d v) ∙ cong₂ R._·_
        (presinv (snd r) (fst d w)) p ∙ R.·InvL _
      k : ℤ
      k = fst (modulo-zero-multiple 2 z null)
      y : fst A
      y = invEq (fst e) k
      q : fst d y ≡ k
      q = secEq (fst e) k
      module I = GroupStr (snd ℤGroup)
      readout : fst d (w H.· (y H.· (y H.· y))) ≡ fst d v
      readout = pres· (snd d) w _ ∙ cong (fst d w +_)
        (pres· (snd d) y _ ∙ cong₂ _+_ q (pres· (snd d) y y ∙ cong₂ _+_ q q)
          ∙ Z.·Comm (pos 3) k ∙ snd (modulo-zero-multiple 2 z null))
        ∙ I.·Assoc _ _ _ ∙ cong (I._· fst d v) (I.·InvR _) ∙ I.·IdL _

    residues : (g : fst A) → fst d g ≡ pos 1 → (v : fst A) →
      Same v H.1g ⊎ (Same v g ⊎ Same v (H.inv g))
    residues g unit v = test (fst t v) refl
      where
      one : fst t g ≡ fst r (pos 1)
      one = cong (fst r) unit
      test : (i : Fin 3) → fst t v ≡ i → Same v H.1g ⊎ (Same v g ⊎ Same v (H.inv g))
      test (0 , _) p = inl (equal v _ (p ∙ toℕ-injective {k = 3} refl ∙ sym (pres1 (snd t))))
      test (1 , _) p = inr (inl (equal v _ (p ∙ toℕ-injective {k = 3} refl ∙ sym one)))
      test (2 , _) p = inr (inr (equal v _ (p ∙ toℕ-injective {k = 3} refl
        ∙ sym (presinv (snd t) g ∙ cong R.inv one))))
      test (suc (suc (suc _)) , e) _ = Empty.rec e
