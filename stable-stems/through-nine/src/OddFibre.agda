{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OddFibre where

-- The two fibre sequences needed for the degree-eleven EHP test.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣIso; hom-botᵣ)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInKer; isInIm; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import OddKernel using (A₂; E₂; odd; OddLift)
import JamesTest
import StemEightFiltration as Filtration

module Comparison (h : JamesTest.James) (p : JamesTest.Agreement h) where
  module F = π'LES h
  module Test = Filtration.Hopf h p

  private
    adj : GroupHom (π'Gr 9 (Ω (S₊∙ 3))) Filtration.A₃
    fst adj = S.map (Iso.fun (botᵣIso {A = S₊∙ 2} 10))
    snd adj = makeIsGroupHom (S.elim2 (λ _ _ → S.isSetPathImplicit)
      (λ f g → cong S.∣_∣₂ (hom-botᵣ {A = S₊∙ 2} 9 f g)))

    unloop = S.map (Iso.fun (botᵣIso {A = S₊∙ 4} 10))
    loop = S.map (Iso.inv (botᵣIso {A = S₊∙ 2} 10))
    inv = S.map (Iso.inv (botᵣIso {A = S₊∙ 4} 10))

    retract : (x : fst (π'Gr 9 (Ω (S₊∙ 5)))) → inv (unloop x) ≡ x
    retract = S.elim (λ _ → S.isSetPathImplicit)
      (λ f → cong S.∣_∣₂ (Iso.ret (botᵣIso {A = S₊∙ 4} 10) f))

    section : (x : fst Filtration.A₃) → fst adj (loop x) ≡ x
    section = S.elim (λ _ → S.isSetPathImplicit)
      (λ f → cong S.∣_∣₂ (Iso.sec (botᵣIso {A = S₊∙ 2} 10) f))

  project = compGroupHom (F.fib→A 9) adj

  module Bottom (j : S₊∙ 2 →∙ F.fib)
    (triangle : (z : fst A₂) → fst project (fst (π'LES.A→B j 9) z) ≡ fst E₂ z) where
    module G = π'LES j
    boundary = G.B→fib 8

    -- Only classes in the boundary image need odd annihilators.
    OddBoundary = (y : fst (π'Gr 9 F.fib)) →
      T.∥ Σ[ k ∈ ℕ ] (pos (odd k) ℤ[ π'Gr 8 G.fib ]· fst boundary y ≡ 1π' 9) ∥₁

    abstract
      descend : OddBoundary → (y : fst (π'Gr 9 F.fib)) → OddLift (fst project y)
      descend torsion y = T.rec T.squash₁ (λ { (k , killed) →
        let m = pos (odd k)
        in T.∣ k , T.map (λ { (z , e) → z , sym (triangle z)
             ∙ cong (fst project) e ∙ homPresℤ· project y m })
           (G.Ker-B→fib⊂Im-A→B 8 (m ℤ[ π'Gr 9 F.fib ]· y)
             (homPresℤ· boundary y m ∙ killed)) ∣₁ }) (torsion y)

      over : (x : fst Filtration.A₃) → isInKer Test.J.H x → isInIm project x
      over x zero = T.map
        (λ { (y , e) → y , cong (fst adj) e ∙ section x })
        (F.Ker-A→B⊂Im-fib→A 9 (loop x)
          (sym (retract _) ∙ cong inv (zero ∙ sym (IsGroupHom.pres1 (snd from)))
            ∙ retract _))
        where
        from : GroupHom (π'Gr 9 (Ω (S₊∙ 5))) (π'Gr 10 (S₊∙ 5))
        fst from = unloop
        snd from = makeIsGroupHom (S.elim2 (λ _ _ → S.isSetPathImplicit)
          (λ f g → cong S.∣_∣₂ (hom-botᵣ {A = S₊∙ 4} 9 f g)))

      exact : OddBoundary → Test.ExactAtThree
      exact torsion x zero = T.rec T.squash₁
        (λ { (y , e) → subst OddLift e (descend torsion y) }) (over x zero)

    complete = λ (t : OddBoundary) → Test.complete (exact t)
