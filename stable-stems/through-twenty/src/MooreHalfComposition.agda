{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module MooreHalfComposition where

-- A Moore half of x with prescribed James value yields one for
-- x ∘ g by composing it with E²g. This lets a choice be made
-- on a smaller chart, before precomposing by a higher stem.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
open import Cubical.Foundations.HLevels using (isSetΣSndProp; isProp×)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Fin using (Fin; discreteFin; any?)
open import Cubical.Relation.Nullary using (Discrete; EquivPresDiscrete; Dec; yes; no)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfLiftDesuspension using (suspend-composite-at)
open import MooreJamesHalf using (module L; η²)
import StemSeven.EtaPre as Pre
open ST using (∣_∣₂)

module At (h : L.James) (n : ℕ) where
  G = π'Gr n (S₊∙ 3)
  Y = π'Gr (suc (suc n)) (S₊∙ 3)
  Z = π'Gr (suc (suc n)) (S₊∙ 5)
  H = L.H h (suc n)
  E² = compGroupHom (suspMapπ'Hom {A = S₊∙ 3} n) (suspMapπ'Hom (suc n))
  q = π'∘∙Hom (suc (suc n)) η²

  Measures : fst G → fst Y → Type₀
  Measures x y = (fst H y ≡ fst E² x) × (pos 2 ℤ[ Y ]· y ≡ fst q (fst E² x))
  Half : fst G → Type₀
  Half x = Σ (fst Y) (Measures x)

  module Select {m : ℕ} (e : Fin m ≃ fst Y) (d : Discrete (fst Z)) where
    private
      dec = EquivPresDiscrete e discreteFin
      decide : (x : fst G) (y : fst Y) → Dec (Measures x y)
      decide x y with d (fst H y) (fst E² x) | dec (pos 2 ℤ[ Y ]· y) (fst q (fst E² x))
      ... | yes p | yes r = yes (p , r)
      ... | no f | _ = no (λ z → f (fst z))
      ... | _ | no f = no (λ z → f (snd z))

    abstract
      choose : (x : fst G) → T.∥ Half x ∥₁ → Half x
      choose x v with any? {n = m} {P = λ i → Measures x (fst e i)} (λ i → decide x (fst e i))
      ... | yes (i , t) = fst e i , t
      ... | no f = Empty.rec (T.rec Empty.isProp⊥ (λ { (z , p) →
        f (invEq e z , subst (Measures x) (sym (secEq e z)) p) }) v)

module Along (h : L.James) (n m : ℕ) where
  private module A = At h n using (E²; G; Half; Z; q)
  private module B = At h m using (E²; G; Half; q)
  D = π'Gr m (S₊∙ (suc n))

  product : fst A.G → fst D → fst B.G
  product = ST.rec2 ST.squash₂ (λ f g → ∣ f ∘∙ g ∣₂)

  private
    module On (g : S₊∙ (suc m) →∙ S₊∙ (suc n)) where
      Eg = suspMap m g
      EEg = suspMap (suc m) Eg
      pre = Pre.With.At.by Eg (S₊∙ 3)
      upper = Pre.With.At.by Eg (S₊∙ 5)

      abstract
        square : (x : fst A.G) → fst upper (fst A.E² x) ≡ fst B.E² (product x ∣ g ∣₂)
        square = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ∣_∣₂
          (sym (cong (suspMap (suc m)) (suspend-composite-at n m f g)
            ∙ suspend-composite-at (suc n) (suc m) (suspMap n f) Eg))

        post : (v : fst A.Z) → fst pre (fst A.q v) ≡ fst B.q (fst upper v)
        post = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ∣_∣₂ (∘∙-assoc η² f EEg)

        send : (x : fst A.G) (z : A.Half x) → B.Half (product x ∣ g ∣₂)
        send x (y , p , r) = fst pre y ,
          L.Right.natural (suc m) (suc n) Eg h y ∙ cong (fst upper) p ∙ square x ,
          sym (homPresℤ· pre y (pos 2)) ∙ cong (fst pre) r
            ∙ post (fst A.E² x) ∙ cong (fst B.q) (square x)

  abstract
    extend : (x : fst A.G) → A.Half x → (g : fst D) → B.Half (product x g)
    extend x z = ST.elim (λ _ → isSetΣSndProp ST.squash₂ λ _ →
      isProp× (ST.squash₂ _ _) (ST.squash₂ _ _)) (λ g → On.send g x z)
