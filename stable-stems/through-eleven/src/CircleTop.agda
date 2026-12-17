{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CircleTop where

-- The two last sphere coordinates in the circle bundle. Doubling
-- eliminates π₁₃(S¹²). The degree of the next cell bounds the
-- remaining coordinate, including on nonsplit spherical classes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.ProjectiveExtension using (L; power; module Sphere)
open import StemSeven.SphereAction using (scale; plus; module Read)
open import StemSeven.CellCollapse using (collapse)
open import StemSeven.TorsionTransfer using (module Torsion)
open import SevenIncidence using (Long)
open import CellPowers using (Period)
open import CellObstruction using (module Arithmetic)
import CircleDecomposition
import CircleReach
import SevenReflection

G = π'Gr 13 (S₊∙ 3)
A = π'Gr 12 (S₊∙ 13)
B = π'Gr 12 (S₊∙ 12)
unit : fst A
unit = ST.∣ idfun∙ _ ∣₂

Cyclic : (fst G → fst G) → Type₀
Cyclic f = T.∥ Σ[ a ∈ fst G ] (pos 7 ℤ[ G ]· a ≡ 1π' 14)
  × ((x : fst G) → T.∥ Σ[ k ∈ ℤ ] f x ≡ k ℤ[ G ]· a ∥₁) ∥₁

abstract
  cyclic-image : (h : GroupHom A G) (z : fst A) (x : fst G) → x ≡ fst h z →
    T.∥ Σ[ k ∈ ℤ ] x ≡ k ℤ[ G ]· fst h unit ∥₁
  cyclic-image h z x p = step (πₙ'Sⁿ-gen-by-idfun 12 z)
    where
    step : Σ[ k ∈ ℤ ] z ≡ k ℤ[ A ]· unit →
      T.∥ Σ[ k ∈ ℤ ] x ≡ k ℤ[ G ]· fst h unit ∥₁
    step (k , r) = T.∣ k , p ∙ cong (fst h) r ∙ homPresℤ· h unit k ∣₁

module On (t : Long) (d : ℕ) (kill : Period d (CircleDecomposition.On.X₁₁ t))
  (two : (x : fst B) → pos 2 ℤ[ B ]· x ≡ 1π' 13) where
  open Long t
  open SevenReflection.On t using (to-R; X₁₃; covers; project)
  module K = CircleDecomposition.On.At t d kill
  module M = GroupStr (snd G)
  times = Torsion.scale G (π'-comm 12 {A = S₊∙ 3})
  D = times 2
  f : fst G → fst G
  f = fst D ∘ fst (times d)

  private
    abstract
      first : (g : S₊ 12 → L) (u : S₊ 13 → S₊ 12) →
        fst D (Sphere.value 12 (g ∘ u)) ≡ 1π' 14
      first g u = Tr.rec (ST.squash₂ _ _) (λ p →
        let h = Read.Along.read 12 (S₊∙ 12) g
            v = ST.∣ u , p ∣₂
        in cong (fst D) (Read.Along.natural 12 (S₊∙ 12) g (u , p))
        ∙ sym (homPresℤ· h v (pos 2)) ∙ cong (fst h) (two v)
        ∙ IsGroupHom.pres1 (snd h))
        (fst (isConnectedPath 1 (isConnectedSubtr 2 11 (sphereConnected 12)) (u (ptSn 13)) (ptSn 12)))

      extends : Sphere.value 12 (project ∘ a₁₃) ≡ 1π' 14
      extends = cong (Sphere.value 12)
          (funExt (λ x → sym (cong (λ w → fst (read (P.inr w))) (P.push x))))
        ∙ Read.Along.natural 12 (S₊∙ 13) c (const∙ _ _)
        ∙ IsGroupHom.pres1 (snd (Read.Along.read 12 (S₊∙ 13) c))
        where
        c : S₊ 13 → L
        c _ = fst (read (P.inr (P.inl _)))

    module Last (g : S₊ 12 → L) (h : S₊ 13 → L)
      (s : (x : X₁₃) → K.u x ≡ g (r₁₂ x) ∙ h (collapse x)) where
      H : GroupHom A G
      H = Read.Along.read 12 (S₊∙ 13) (power 2 ∘ h)
      a = fst H unit

      abstract
        value : (y : S₊ 13 → X₁₃) (p : collapse (y (ptSn 13)) ≡ ptSn 13) →
          f (Sphere.value 12 (project ∘ y)) ≡ fst H ST.∣ collapse ∘ y , p ∣₂
        value y p = cong (fst D) (sym (scale 12 d (project ∘ y))
            ∙ cong (Sphere.value 12) (funExt (s ∘ y)) ∙ plus 12 (g ∘ r₁₂ ∘ y) (h ∘ collapse ∘ y))
          ∙ IsGroupHom.pres· (snd D) _ _
          ∙ cong (λ z → M._·_ z (fst D (Sphere.value 12 (h ∘ collapse ∘ y)))) (first g (r₁₂ ∘ y)) ∙ M.·IdL _
          ∙ sym (scale 12 2 (h ∘ collapse ∘ y))
          ∙ Read.Along.natural 12 (S₊∙ 13) (power 2 ∘ h) (collapse ∘ y , p)

        period : pos 7 ℤ[ G ]· a ≡ 1π' 14
        period = T.rec (ST.squash₂ _ _) (λ { (q , j , p , r) →
          subst (λ n → pos n ℤ[ G ]· a ≡ 1π' 14) p
            (Arithmetic.positive G a j (sym (homPresℤ· H unit j)
              ∙ cong (fst H) (sym r) ∙ sym (value a₁₃ q) ∙ cong f extends
              ∙ cong (fst D) (rUnitℤ· G (pos d)) ∙ rUnitℤ· G (pos 2))) }) pointed

        spans : (x : fst G) → T.∥ Σ[ k ∈ ℤ ] f x ≡ k ℤ[ G ]· a ∥₁
        spans x = T.rec T.squash₁ (λ { (y , r) → solve y r })
          (CircleReach.From.reach 10 to-R covers x)
          where
          solve : (y : S₊ 13 → X₁₃) → Sphere.value 12 (project ∘ y) ≡ x →
            T.∥ Σ[ k ∈ ℤ ] f x ≡ k ℤ[ G ]· a ∥₁
          solve y r =
            Tr.rec T.squash₁ (λ (p : collapse (y (ptSn 13)) ≡ ptSn 13) →
              cyclic-image H ST.∣ collapse ∘ y , p ∣₂ (f x) (cong f (sym r) ∙ value y p))
            (fst (isConnectedPath 1 (isConnectedSubtr 2 12 (sphereConnected 13))
              (collapse (y (ptSn 13))) (ptSn 13)))

  upper : Cyclic f
  upper = T.map (λ { (g , h , s) → Last.a g h s , Last.period g h s , Last.spans g h s }) K.split
