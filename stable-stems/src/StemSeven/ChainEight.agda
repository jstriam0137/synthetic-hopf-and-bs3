{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ChainEight where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import StemSeven.CircleExponents using (Exponent)
open import StemSeven.ProjectiveExtension using (L; module Sphere)

private
  module ExcisionEight where
    -- Read the relevant part of a nine-dimensional homotopy group
    -- on the lower skeleton. Blakers–Massey gives a lift of a sphere
    -- whenever its image in the relative quotient is null.
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv using (fiber)
    open import Cubical.Foundations.HLevels using (isPropΠ)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.Data.Unit using (Unit; tt)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
    open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
    open import Cubical.Homotopy.Group.Base
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import StemSeven.SphereAction using (module Read)
    import SyntheticGeometry.Cellular.HomotopyDimension as Dim

    private
      S = π'Gr 9 (S₊∙ 3)

    module On {A B : Type₀} (j : A → B) (ca : isConnected 3 A)
      (cj : isConnectedFun 9 j) (f : B → L) where
      Reaches : fst S → Type₀
      Reaches x = T.∥ Σ[ z ∈ (S₊ 9 → A) ] Sphere.value 8 (f ∘ j ∘ z) ≡ x ∥₁

      private
        module BM = BlakersMassey□ (λ (_ : A) → tt) j 2 8
          (isConnected→isConnectedFun _ ca) cj

        abstract
          factor : (y : S₊ 9 → B) → ((x : S₊ 9) → Path (P.cofib j) (P.inl tt) (P.inr (y x))) →
            Reaches (Sphere.value 8 (f ∘ y))
          factor y p = T.map (λ h → (λ x → fst (h x)) , cong (Sphere.value 8)
            (funExt λ x → cong f (cong (snd ∘ fst) (snd (h x)))))
            (Dim.sphere 9 (λ x → fiber BM.toPullback ((tt , y x) , p x))
              (λ x → BM.isConnected-toPullback ((tt , y x) , p x)))

        module At (b : B) (p : Path (P.cofib j) (P.inr b) (P.inl tt)) where
          X : Pointed₀
          X = B , b
          G = π'Gr 8 X
          h : X →∙ P.cofib∙ j
          h = P.inr , p
          send = π'∘∙Hom 8 h
          module U = Read.Along 8 X f

          abstract
            exact : (x : fst G) → fst send x ≡ 1π' 9 → Reaches (fst U.read x)
            exact = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → T.squash₁))) λ u e →
              T.rec T.squash₁ (λ q → subst Reaches (U.natural u)
                (factor (fst u) (λ x → sym (cong (λ r → fst r x) q))))
                (Iso.fun (ST.PathIdTrunc₀Iso {a = h ∘∙ u} {b = const∙ _ _}) e)

            scale : (k : ℕ) → Exponent k (π'Gr 8 (P.cofib∙ j)) →
              (u : S₊∙ 9 →∙ X) → Reaches (pos k ℤ[ S ]· Sphere.value 8 (f ∘ fst u))
            scale k high u = subst Reaches (homPresℤ· U.read ST.∣ u ∣₂ (pos k)
              ∙ cong (pos k ℤ[ S ]·_) (sym (U.natural u)))
              (exact (pos k ℤ[ G ]· ST.∣ u ∣₂) (homPresℤ· send ST.∣ u ∣₂ (pos k) ∙ high _))

      abstract
        compress : (k : ℕ) → Exponent k (π'Gr 8 (P.cofib∙ j)) →
          (y : S₊ 9 → B) → Reaches (pos k ℤ[ S ]· Sphere.value 8 (f ∘ y))
        compress k high y = Tr.rec T.squash₁ (λ p → At.scale (y (ptSn 9)) p k high (y , refl))
          (fst (isConnectedPath 1 (isConnectedSubtr 2 8 (isConnectedCofib 8 cj))
            (P.inr (y (ptSn 9))) (P.inl tt)))

-- The last two cells have no effect on multiplication by five
-- followed by reading into the loop space.
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.MooreJamesCell using (R)
open import StemSeven.FromThree using (S)
open import StemSeven.CellChain using (Chain; module On)
open import StemSeven.PairCollapse using (inc; pair; collapse)

private
  based : Type₀ → Type₀
  based A = Σ[ a ∈ A ] Exponent 5 (π'Gr 8 (A , a))

  abstract
    transfer : {A B : Type₀} → A ≃ B → isConnected 2 A → based B →
      (a : A) → Exponent 5 (π'Gr 8 (A , a))
    transfer e c p a x = let q = subst based (sym (ua e)) p in
      Tr.rec (ST.squash₂ _ _) (λ r → subst (λ b → Exponent 5 (π'Gr 8 (_ , b))) r (snd q) x)
        (fst (isConnectedPath 1 c (fst q) a))

    extend : {A B : Type₀} (u : A → B) → isConnected 2 A → isConnected 3 B →
      isConnected 3 (P.cofib u)
    extend u ca cb = isConnectedCofib 1 (isConnectedFunCancel' u (λ _ → tt) 2
      (isConnected→isConnectedFun 3 cb) (isConnected→isConnectedFun 2 ca))

module For (t : Chain R) where
  open On t
  X₈ = P.cofib a₇
  j : X₈ → X₁₀
  j = inc a₉ ∘ inc a₈
  w : S₊ 9 → S₊ 9
  w = collapse ∘ a₉
  f : X₁₀ → L
  f = fst ∘ link
  read₈ : X₈ → L
  read₈ = f ∘ j
  Reaches : fst S → Type₀
  Reaches x = T.∥ Σ[ z ∈ (S₊ 9 → X₈) ] Sphere.value 8 (read₈ ∘ z) ≡ x ∥₁

  private
    abstract
      conn : isConnected 3 X₈
      conn = extend a₇ (isConnectedSubtr 2 6 (sphereConnected 7))
        (extend a₆ (isConnectedSubtr 2 5 (sphereConnected 6))
        (extend a₅ (isConnectedSubtr 2 4 (sphereConnected 5))
        (extend a₄ (isConnectedSubtr 2 3 (sphereConnected 4))
        (extend a₃ (isConnectedSubtr 2 2 (sphereConnected 3))
          (isConnectedSubtr 3 1 (sphereConnected 3))))))

      step : isConnectedFun 9 j
      step = isConnectedComp (inc a₉) (inc a₈) 9
        (inrConnected 9 (λ _ → tt) a₉
          (isConnected→isConnectedFun 9 (isConnectedSubtr 9 1 (sphereConnected 9))))
        (inrConnected 9 (λ _ → tt) a₈ (isConnected→isConnectedFun 9 (sphereConnected 8)))

      high : Exponent 5 (π'Gr 8 (P.cofib∙ w)) → Exponent 5 (π'Gr 8 (P.cofib∙ j))
      high p = transfer (pair a₈ a₉) (isConnectedSubtr 2 8 (isConnectedCofib 8 step))
        (P.inl tt , p) (P.inl tt)

  abstract
    compress : Exponent 5 (π'Gr 8 (P.cofib∙ w)) →
      (y : S₊ 9 → X₁₀) → Reaches (pos 5 ℤ[ S ]· Sphere.value 8 (f ∘ y))
    compress p = ExcisionEight.On.compress j conn step f 5 (high p)
