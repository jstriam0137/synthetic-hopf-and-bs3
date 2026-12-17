{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesCone where

private
  module JamesCompare where
    -- Repeated suspension of the plane comparison. Work with free
    -- nullhomotopies, so each adjunction only takes meridians to paths.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.GroupoidLaws using (cong-∙)
    open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
    open import Cubical.HITs.Sn using (S₊; S₊∙)
    open import Cubical.HITs.Susp using (Susp; north; south; merid; suspFun)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
    open import Cubical.Homotopy.Group.SuspensionMap using (botᵣ)
    open import JamesPlane using (Flat; comparison)
    import JamesRimPrimaryLift as Stage

    private
      adj : {X Y : Type₀} (f : Susp X → Y) → X → f north ≡ f south
      adj f x = cong f (merid x)

      up : {X Y : Type₀} {a b : Y} → (X → a ≡ b) → Susp X → Y
      up {a = a} g north = a
      up {b = b} g south = b
      up g (merid x i) = g x i

      down : {X Y : Type₀} (f : Susp X → Y) → Flat f → Flat (adj f)
      down f = T.rec T.squash₁ λ { (c , h) →
        subst (λ g → Flat (adj g)) (sym (funExt h)) T.∣ refl , (λ _ → refl) ∣₁ }

      raise : {X Y : Type₀} (f : Susp X → Y) → Flat (adj f) → Flat f
      raise {X} f = T.rec T.squash₁ λ { (p , h) → subst Flat (sym (path p h))
        T.∣ f north , reduce p ∣₁ }
        where
        path : (p : f north ≡ f south) (h : ∀ x → adj f x ≡ p) → f ≡ up (λ _ → p)
        path p h j north = f north
        path p h j south = f south
        path p h j (merid x i) = h x j i

        reduce : (p : f north ≡ f south) (x : Susp X) → up (λ _ → p) x ≡ f north
        reduce p north = refl
        reduce p south = sym p
        reduce p (merid x i) j = p (i ∧ ~ j)

    S : ℕ → Type₀
    S d = S₊ (suc (suc d))

    rise : (k : ℕ) {m n : ℕ} → (S m → S n) → S (k + m) → S (k + n)
    rise zero f = f
    rise (suc k) f = suspFun (rise k f)

    read : (S₊ 12 → typ Stage.stage) → S₊ 13 → S₊ 3
    read z = up (fst Stage.read-word ∘ z)

    module At (z : S₊ 12 → typ Stage.stage) (ρ : S₊ 12 → S₊ 12) where
      abstract
        apply : (k : ℕ) {Y : Type₀} (t : S (k + 1) → Y)
          → Flat (t ∘ rise k (suspFun (fst HopfMap)))
          → ((a : S (k + 4) → Y) → a north ≡ t north →
             (w : S₊ 12 → S₊ 5) → Flat (a ∘ rise k (suspFun (w ∘ ρ))))
          → ((v : S (k + 3) → Y) → v north ≡ t north →
             Flat (v ∘ rise k (suspFun (fst Stage.collapse ∘ z ∘ ρ))))
          → Flat (t ∘ rise k (read (z ∘ ρ)))
        apply zero t p small top = raise (t ∘ read (z ∘ ρ))
          (comparison u z ρ vanishes
            (λ h w → down (up h ∘ suspFun (w ∘ ρ)) (small (up h) refl w))
            (λ v → down (up v ∘ suspFun (fst Stage.collapse ∘ z ∘ ρ)) (top (up v) refl)))
          where
          u : typ Stage.stage → t north ≡ t north
          u a = cong t (fst Stage.read-word a)

          vanishes : Flat (λ x → u (fst (fst Stage.bottom (fst HopfMap x))))
          vanishes = T.map (λ { (c , h) → c ∙ sym (cong t (merid north)) , λ x →
            cong (cong t) (cong (λ l → fst l (fst HopfMap x)) Stage.bottom-unit)
            ∙ cong-∙ t (merid (fst HopfMap x)) (sym (merid north))
            ∙ cong (_∙ sym (cong t (merid north))) (h x) })
            (down (t ∘ suspFun (fst HopfMap)) p)
        apply (suc k) t p small top = raise (t ∘ rise (suc k) (read (z ∘ ρ)))
          (apply k (adj t) (down (t ∘ rise (suc k) (suspFun (fst HopfMap))) p)
            (λ h _ w → down (up h ∘ rise (suc k) (suspFun (w ∘ ρ)))
              (small (up h) refl w))
            (λ v _ → down (up v ∘ rise (suc k) (suspFun (fst Stage.collapse ∘ z ∘ ρ)))
              (top (up v) refl)))

-- The two tests from the projective-plane comparison are on a
-- suspended seventh stem and an eighth stem, both with target Cη₉.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isProp→isOfHLevelSuc)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereElim)
open import Cubical.HITs.Susp using (north; south; merid; suspFun)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣ)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import SuspensionComposition using (iterate; module Along)
open import HigherStems.ScalarComposition using (degree; source-degree)
open import SevenFibreHopf using (module Adj)
open import LowProducts using (η)
open import JamesPlane using (Flat)
open JamesCompare using (rise; read; module At)
import JamesRimPrimaryLift as Stage

private
  C = PointedArrow.Cofiber (η 6)
  i₉ = PointedArrow.quotient (η 6)
  project = π'∘∙Hom 18 i₉
  d = degree 11 9
  module L = Adj (S₊∙ 2) 11
  F = compGroupHom (π'∘∙Hom 11 Stage.read-word) (compGroupHom L.up (iterate 12 2 6))
  G = π'Gr 18 (S₊∙ 9)

ConeTopTest : Type₀
ConeTopTest = (a : S₊∙ 12 →∙ C) (z : π' 12 (S₊∙ 5)) →
  isInKer (π'∘∙Hom 18 a) (pos 9 ℤ[ π'Gr 18 (S₊∙ 12) ]· fst (iterate 11 4 7) z)

ConeEightTest : Type₀
ConeEightTest = (v : S₊∙ 11 →∙ C) (x : π' 19 (S₊∙ 11)) → isInKer (π'∘∙Hom 18 v) x

private
  abstract
    forget : {m n : ℕ} (a : S₊∙ (suc n) →∙ C) (f : S₊∙ (suc m) →∙ S₊∙ (suc n)) →
      isInKer (π'∘∙Hom m a) ∣ f ∣₂ → Flat (fst a ∘ fst f)
    forget a f e = T.map (λ p → pt C , λ x → cong (λ k → fst k x) p)
      (Iso.fun (ST.PathIdTrunc₀Iso {a = a ∘∙ f} {b = const∙ _ _}) e)

    base : Flat (fst i₉ ∘ rise 6 (suspFun (fst HopfMap)))
    base = forget i₉ (Along.ordinary 2 1 7 HopfMap)
      (cong (fst (π'∘∙Hom 9 i₉)) (sym (Along.computes 2 1 7 HopfMap))
       ∙ cong ∣_∣₂ (PointedArrow.quotient-null (η 6)))

    small : ConeTopTest → (a : S₊∙ 12 →∙ C) → (w : S₊ 12 → S₊ 5) →
      Flat (fst a ∘ rise 6 (suspFun (w ∘ fst d)))
    small test a w = T.rec T.squash₁ (λ p → prove (w , p))
      (sphereElim 4 {A = λ x → T.∥ x ≡ north ∥₁} (λ _ → isProp→isOfHLevelSuc 4 T.squash₁)
        T.∣ refl ∣₁ (w north))
      where
      prove : (u : S₊∙ 12 →∙ S₊∙ 5) → Flat (fst a ∘ rise 6 (suspFun (fst u ∘ fst d)))
      prove u = forget a (Along.ordinary 11 4 7 (u ∘∙ d))
        (cong (fst (π'∘∙Hom 18 a)) (sym (Along.computes 11 4 7 (u ∘∙ d))
          ∙ cong (fst (iterate 11 4 7)) (source-degree 11 9 u)
          ∙ homPresℤ· (iterate 11 4 7) ∣ u ∣₂ (pos 9)) ∙ test a ∣ u ∣₂)

    result : ConeTopTest → ConeEightTest → (z : S₊∙ 12 →∙ Stage.stage) →
      Flat (fst i₉ ∘ rise 6 (read (fst z ∘ fst d)))
    result lo hi z = At.apply (fst z) (fst d) 6 (fst i₉) base
      (λ a p → small lo (a , p ∙ snd i₉))
      λ v p → forget (v , p ∙ snd i₉) (suspFun (rise 5 (suspFun (fst Stage.collapse ∘ fst z ∘ fst d))) , refl)
        (hi (v , p ∙ snd i₉) _)

    reads : (z : S₊∙ 12 →∙ Stage.stage) →
      fst (botᵣ {A = S₊∙ 2} 12 (Stage.read-word ∘∙ z)) ≡ read (fst z)
    reads z j north = north
    reads z j south = north
    reads z j (merid x i) = fst Stage.read-word (fst z x) i

    finish : (f : S₊∙ 13 →∙ S₊∙ 3) → Flat (fst i₉ ∘ rise 6 (fst f)) →
      isInKer project (fst (iterate 12 2 6) ∣ f ∣₂)
    finish f e = cong (fst project) (Along.computes 12 2 6 f) ∙
      Iso.inv (ST.PathIdTrunc₀Iso {a = g} {b = const∙ _ _}) (T.map (λ { (c , h) →
        constantPointed≡ g (funExt λ x → h x ∙ sym (h north) ∙ snd g) }) e)
      where
      g : S₊∙ 19 →∙ C
      g = i₉ ∘∙ Along.ordinary 12 2 6 f

-- This applies to every representative on the James stage,
-- including the marked choices of ε′.
abstract
  kill : ConeTopTest → ConeEightTest → (z : π' 12 Stage.stage) →
    isInKer project (pos 9 ℤ[ G ]· fst F z)
  kill lo hi = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
    cong (fst project) (sym (homPresℤ· F ∣ u ∣₂ (pos 9)) ∙ cong (fst F) (sym (source-degree 11 9 u)))
    ∙ finish (botᵣ {A = S₊∙ 2} 12 (Stage.read-word ∘∙ (u ∘∙ d)))
      (subst (λ h → Flat (fst i₉ ∘ rise 6 h)) (sym (reads (u ∘∙ d))) (result lo hi u))
