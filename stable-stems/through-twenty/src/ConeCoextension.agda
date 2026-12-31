{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ConeCoextension where

-- A converse to the coextension construction in the Blakers–Massey
-- range. Over all meridians together, then move the marked point and
-- its nullhomotopy in the same fibre of the attaching map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Path using (PathP≡compPath; PathP→compPathR)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
import Toda

module For {n : ℕ} {B : Pointed₀} (u : S₊∙ (suc n) →∙ B)
  {a b : ℕ} (source : isConnected (suc a) (S₊ (suc n)))
  (connected : isConnectedFun (suc (suc b)) (fst u))
  (m : ℕ) (range : suc (suc m) ≤ a + suc b) where
  private
    A = S₊∙ (suc n)
    X = S₊∙ (suc m)
    C = P.cofib∙ (fst u)
    j : typ B → typ C
    j = P.inr
    module BM = BlakersMassey□ (λ _ → tt) (fst u) a (suc b)
      (isConnected→isConnectedFun _ source) connected

  module At {D : Pointed₀} (f : B →∙ D) (v : S₊∙ (suc (suc m)) →∙ C) where
    module Triple (h : X →∙ A) = Toda.Triple f u h
    Presentation : Type₀
    Presentation = Σ[ h ∈ (X →∙ A) ] Σ[ q ∈ Triple.Right h ] v ≡ Triple.coextension h q

    private
      last : fst v south ≡ j (pt B)
      last = sym (cong (fst v) (merid (pt X))) ∙ snd v ∙ P.push (pt A) ∙ cong j (snd u)

      r : typ X → pt C ≡ j (pt B)
      r x = sym (snd v) ∙∙ cong (fst v) (merid x) ∙∙ last

      normal : S₊ (suc (suc m)) → typ C
      normal north = pt C
      normal south = j (pt B)
      normal (merid x i) = r x i

      abstract
        normalize : v ≡ (normal , refl)
        normalize = ΣPathP (funExt eq , λ i k → snd v (i ∨ k))
          where
          eq : (x : S₊ (suc (suc m))) → fst v x ≡ normal x
          eq north = snd v
          eq south = last
          eq (merid x i) k = doubleCompPath-filler (sym (snd v)) (cong (fst v) (merid x)) last k i

      module Over (s : (x : typ X) → fiber BM.toPullback ((tt , pt B) , r x)) where
        g : typ X → typ A
        g = fst ∘ s
        p : (x : typ X) → fst u (g x) ≡ pt B
        p x = cong (snd ∘ fst) (snd (s x))
        base : fiber (fst u) (pt B)
        base = g (pt X) , p (pt X)
        e : (x : typ X) → P.push (g x) ∙ cong j (p x) ≡ r x
        e x = transport (PathP≡compPath (P.push (g x)) (cong j (p x)) (r x))
          (λ i → snd (snd (s x) i))

        module Point (l : Path (fiber (fst u) (pt B)) base (pt A , snd u)) where
          h : X →∙ A
          h = g , cong fst l

          pointed : snd (u ∘∙ h) ≡ p (pt X)
          pointed = sym (PathP→compPathR {p = cong (fst u) (snd h)} {q = refl}
            (λ i → snd (l i)) ∙ cong (cong (fst u) (snd h) ∙_) (sym (rUnit (snd u))))

          q : Triple.Right h
          q = ΣPathP (funExt p , subst (λ z → PathP (λ i → p (pt X) i ≡ pt B) z refl)
            (sym pointed) (λ i k → p (pt X) (i ∨ k)))

          result : Presentation
          result = h , q , normalize ∙ ΣPathP (funExt eq , refl)
            where
            eq : (y : S₊ (suc (suc m))) → normal y ≡ fst (Triple.coextension h q) y
            eq north = refl
            eq south = refl
            eq (merid x i) k = e x (~ k) i

        abstract
          present : T.∥ Presentation ∥₁
          present = Tr.rec T.squash₁ (λ p → T.∣ Point.result p ∣₁)
            (fst (isConnectedPath 1 (isConnectedSubtr' b 2 (connected (pt B)))
              base (pt A , snd u)))

    abstract
      onto : T.∥ Presentation ∥₁
      onto = T.rec T.squash₁ Over.present
        (Dim.sphere (suc m) (λ x → fiber BM.toPullback ((tt , pt B) , r x))
          (λ x → isConnectedFun≤ _ _ _ range BM.isConnected-toPullback ((tt , pt B) , r x)))
