{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TorsionFibreLifts where

-- Two lifts through a homotopy fibre differ by a loop-valued map.
-- If the corresponding loop group has no p-torsion, the two lifts
-- therefore induce identical readings on the p-torsion subgroup.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Path using (PathP≡doubleCompPathˡ)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Connected
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.Truncation as Tr
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import PrimaryVanishing using (Free)
open import ThreeByThree using (Period)
open S using (∣_∣₂)

abstract
  based : {X Y : Pointed₀} → isConnected 3 (typ Y) → (f g : X →∙ Y) →
    fst f ≡ fst g → ∣ f ∣₂ ≡ ∣ g ∣₂
  based {X} {Y} c f g e = Tr.rec {n = 1} (S.squash₂ _ _) (λ t →
    cong ∣_∣₂ (ΣPathP (e , toPathP t)))
    (fst (isConnectedPath 1 (isConnectedPath 2 c _ _)
      (transport (λ i → e i (pt X) ≡ pt Y) (snd f)) (snd g)))

module At (n p : ℕ) {X A B : Pointed₀} (a : A →∙ B)
  (c : isConnected 3 (typ B)) (z : Free p (π'Gr n (Ω B))) where
  module Q = π'LES a
  open Q using (fib)
  G = π'Gr n X

  private
    abstract
      trivial : (v : typ X → typ (Ω B)) (x : fst G) → Period p G x →
        T.∥ Σ[ b ∈ v (pt X) ≡ refl ] fst (π'∘∙Hom {A = X} {B = Ω B} n (v , b)) x ≡
          Cubical.Homotopy.Group.Base.1π' _ ∥₁
      trivial v x e = Tr.rec {n = 1} T.squash₁ (λ b →
        let h = π'∘∙Hom {A = X} {B = Ω B} n (v , b)
        in T.∣ b , z (fst h x) (sym (homPresℤ· h x (pos p))
          ∙ cong (fst h) e ∙ IsGroupHom.pres1 (snd h)) ∣₁)
        (fst (isConnectedPath 1 (isConnectedPath 2 c _ _) (v (pt X)) refl))

  module Compare (cf : isConnected 3 (typ fib)) (f g : X →∙ fib)
    (e : fst ∘ fst f ≡ fst ∘ fst g) where
    private
      v : typ X → typ (Ω B)
      v x = sym (snd (fst f x)) ∙∙ cong (fst a) (λ i → e i x) ∙∙ snd (fst g x)

      path : (x : typ X) → v x ≡ refl → fst f x ≡ fst g x
      path x t = ΣPathP ((λ i → e i x) , λ i j → h j i)
        where
        h : PathP (λ j → snd (fst f x) j ≡ snd (fst g x) j)
          (cong (fst a) (λ i → e i x)) refl
        h = transport (sym (PathP≡doubleCompPathˡ _ _ _ _)) t

    abstract
      same : (x : fst G) → Period p G x →
        fst (π'∘∙Hom n f) x ≡ fst (π'∘∙Hom n g) x
      same = S.elim (λ _ → isProp→isSet (λ _ _ → funExt λ _ → S.squash₂ _ _ _ _))
        λ u t → T.rec (S.squash₂ _ _) (λ { (b , s) → T.rec (S.squash₂ _ _) (λ h →
          based cf (f ∘∙ u) (g ∘∙ u) (funExt λ y → path (fst u y) (λ i → fst (h i) y)))
          (Iso.fun S.PathIdTrunc₀Iso s) }) (trivial v ∣ u ∣₂ t)
