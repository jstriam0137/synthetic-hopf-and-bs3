{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FibreLiftingSquare where

-- For f : A → B write i for the inclusion of its fibre. When πₙ of
-- its image is p-divisible and πₙ₋₁ i is injective on p-torsion, πₙ f
-- has the lifting property against multiplication by p.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm; Inverse; module Torsion)
open import MultipleLift using (Divides)
open import RelativeMultiple using (Divisible)
open import ThreeByThree using (Period; Reflects)
import CoprimeComparison

open IsGroupHom

Projected : (p : ℕ) {G H : Group₀} → GroupHom G H → Type₀
Projected p {G} {H} g = (x : fst G) → T.∥ Σ[ v ∈ fst G ] pos p ℤ[ H ]· fst g v ≡ fst g x ∥₁

module Through (p : ℕ) {V G H : Group₀} (c : Comm H) (j : GroupHom V G) (g : GroupHom G H) where
  private
    module X = GroupStr (snd G)
    module Y = GroupStr (snd H)

  abstract
    projected : ((x : fst G) →
      T.∥ Σ[ v ∈ fst V ] Σ[ w ∈ fst G ] fst j v X.· (pos p ℤ[ G ]· w) ≡ x ∥₁) →
      (m : ℕ) → Inverse m p → ((v : fst V) → Period m H (fst g (fst j v))) → Projected p g
    projected covers m inv small x = T.map (λ { (v , w , t) →
      (pos (fst inv) ℤ[ G ]· fst j v) X.· w ,
      cong (pos p ℤ[ H ]·_) (pres· (snd g) _ _ ∙ cong (Y._· fst g w)
        (homPresℤ· g _ (pos (fst inv)))) ∙ pres· (snd (Torsion.scale H c p)) _ _
      ∙ cong₂ Y._·_ (sym (homPresℤ· (Torsion.scale H c (fst inv)) _ (pos p))
        ∙ snd inv H _ (small v)) (sym (homPresℤ· g w (pos p)))
      ∙ sym (pres· (snd g) _ _) ∙ cong (fst g) t }) (covers x)

module At (p n : ℕ) {A B : Pointed₀} (f : A →∙ B) where
  module F = π'LES f
  private module Q = CoprimeComparison.Along p (π'-comm n {A = A}) (F.A→B (suc n))

  abstract
    from-image : Projected p (F.fib→A (suc n)) → Reflects p (F.fib→A n) → Divides p (F.A→B (suc n))
    from-image div test = Q.square
      (λ x e → T.rec T.squash₁ (λ { (v , t) → T.map
        (λ { (w , u) → fst (F.fib→A (suc n)) w ,
          u ∙ t ,
          F.Im-fib→A⊂Ker-A→B (suc n) _ T.∣ w , refl ∣₁ }) (div v) })
        (F.Ker-A→B⊂Im-fib→A (suc n) x e))
      (λ y a → F.Ker-B→fib⊂Im-A→B n y (test _ (sym (homPresℤ· (F.B→fib n) y (pos p))
        ∙ F.Im-A→B⊂Ker-B→fib n _ a) (F.Im-B→fib⊂Ker-fib→A n _ T.∣ y , refl ∣₁)))

    square : Divisible p (π'Gr (suc n) F.fib) → Reflects p (F.fib→A n) → Divides p (F.A→B (suc n))
    square div = from-image (λ x → T.map (λ { (w , u) → w ,
      sym (homPresℤ· (F.fib→A (suc n)) w (pos p)) ∙ cong (fst (F.fib→A (suc n))) u }) (div x))
