{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TodaPostExclusion where

-- When the left indeterminacy vanishes, one representative
-- outside f_* proves the same fact for the whole triple.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Susp using (Susp∙)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import HopfLiftDesuspension using (suspend-composite-at)
import TodaCoset
open IsGroupHom

module Triple {m n : ℕ} {C D : Pointed₀} (f : C →∙ D)
  (g : S₊∙ (suc n) →∙ C) (h : S₊∙ (suc m) →∙ S₊∙ (suc n)) where
  open TodaCoset.For f g h
  open B.K using (Candidate; Member)
  private
    module A = GroupStr (snd R)
    module V = GroupStr (snd G)
  abstract
    exclude : ((z : fst L) → isInKer pre z) →
      (u : Candidate) → ¬ isInIm post (fst u) →
      (x : fst G) → Member x → ¬ isInIm post x
    exclude l u out x hx p = out (T.map2 (λ { (v , t) (z , w , e) →
      v A.· w , pres· (snd post) v w ∙ cong (V._· fst post w) t
        ∙ sym (cong (V._· (x V.· fst post w)) (l z) ∙ V.·IdL _) ∙ e })
        p (difference (x , hx) u))

-- Suspension reflects membership in the postcomposition image
-- whenever the source suspends onto and the target suspends monically.
module Step {m n : ℕ} {D : Pointed₀} (f : S₊∙ (suc n) →∙ D) where
  post = π'∘∙Hom m f
  next = π'∘∙Hom (suc m) (suspMap n f)
  up = suspMapπ'Hom {A = S₊∙ (suc n)} m
  E = suspMapπ'Hom {A = D} m
  private
    module G = GroupStr (snd (π'Gr (suc m) (Susp∙ (typ D))))
    module H = GroupStr (snd (π'Gr (suc m) (S₊∙ (suc (suc n)))))
    abstract
      square : (x : fst (π'Gr m (S₊∙ (suc n)))) →
        fst E (fst post x) ≡ fst next (fst up x)
      square = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        cong ST.∣_∣₂ (suspend-composite-at n m f u)

  module With (onto : isSurjective up) (mono : isMono E) where
    abstract
      exclude : (x : fst (π'Gr m D)) → ¬ isInIm post x → ¬ isInIm next (fst E x)
      exclude x out h = out (T.rec T.squash₁ (λ { (y , p) → T.map
        (λ { (v , t) → v , mono (square v ∙ cong (fst next) t ∙ p) }) (onto y) }) h)

      negative : (x : fst (π'Gr m D)) → ¬ isInIm post x →
        ¬ isInIm next (G.inv (fst E x))
      negative x out h = exclude x out (T.map (λ { (v , t) →
        H.inv v , presinv (snd next) v ∙ cong G.inv t
          ∙ GroupTheory.invInv (π'Gr (suc m) (Susp∙ (typ D))) _ }) h)
