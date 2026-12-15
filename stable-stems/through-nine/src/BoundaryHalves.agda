{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BoundaryHalves where

-- A mod-two test for the eighth stem. The halves may initially live
-- anywhere in π₉(G). Exactness and π₉(S²) ≅ C₃ put them in the image.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInIm; isInKer; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import UnstableClient using (nine-two)
open import StemEightBound using (A₃; A₉; sixfold; ImageTwo; stable)
open import StemEightFiltration using (exponent)
open import StemThree.FiniteFamilyBound using (isPropImageBound)
import JamesTest
import JamesFibreComparison as Comparison
import OddKernel

private
  S₂ = π'Gr 8 (S₊∙ 2)
  module B = GroupStr (snd S₂)
  open IsGroupHom

  no-two : (x : fst S₂) → pos 2 ℤ[ S₂ ]· x ≡ B.1g → x ≡ B.1g
  no-two x p = sym (B.·IdR x) ∙ cong (x B.·_) (sym p) ∙ Chart.period 2 S₂ nine-two x

  -- Two representatives with the same boundary have the same stable image.
  compare : {D V : Group₀} (d : GroupHom D V) (q : GroupHom D A₉)
    → ((x : fst D) → isInKer d x → isInKer q x)
    → (x y : fst D) → fst d x ≡ fst d y → isInKer q y → isInKer q x
  compare {D} {V} d q kill x y e z =
    sym (K.·IdR (fst q x)) ∙ cong (fst q x K.·_) (sym unit)
    ∙ sym (pres· (snd q) x (M.inv y)) ∙ kill (x M.· M.inv y)
       (pres· (snd d) x (M.inv y) ∙ cong₂ N._·_ e (presinv (snd d) y) ∙ N.·InvR _)
    where
    module M = GroupStr (snd D)
    module N = GroupStr (snd V)
    module K = GroupStr (snd A₉)
    unit : fst q (M.inv y) ≡ K.1g
    unit = presinv (snd q) y ∙ cong K.inv z ∙ sym (K.·IdL _) ∙ K.·InvR _

module On (h : JamesTest.James) (p : JamesTest.Agreement h) where
  module L = Comparison.On h p
  module G = L.G
  D = π'Gr 9 L.C.F.fib
  V = π'Gr 8 G.fib
  d = L.boundary
  q = compGroupHom L.C.project sixfold

  Halves = (y : fst D) → T.∥ Σ[ v ∈ fst V ] pos 2 ℤ[ V ]· v ≡ fst d y ∥₁

  abstract
    lift-half : Halves → (y : fst D) →
      T.∥ Σ[ w ∈ fst D ] pos 2 ℤ[ V ]· fst d w ≡ fst d y ∥₁
    lift-half halves y = T.rec T.squash₁ (λ { (v , e) →
      T.map (λ { (w , r) → w , cong (pos 2 ℤ[ V ]·_) r ∙ e })
        (G.Ker-fib→A⊂Im-B→fib 8 v (no-two _
          (sym (homPresℤ· (G.fib→A 8) v (pos 2))
          ∙ cong (fst (G.fib→A 8)) e
          ∙ G.Im-B→fib⊂Ker-fib→A 8 (fst d y) T.∣ y , refl ∣₁))) }) (halves y)

    eighth : Halves → (y : fst D) →
      T.∥ Σ[ w ∈ fst D ] fst d (pos 8 ℤ[ D ]· w) ≡ fst d y ∥₁
    eighth halves y = T.rec T.squash₁ (λ { (a , ea) →
      T.rec T.squash₁ (λ { (b , eb) →
        T.map (λ { (c , ec) → c , homPresℤ· d c (pos 8)
          ∙ multiply V (fst d c) 2 4
          ∙ cong (pos 2 ℤ[ V ]·_) (multiply V (fst d c) 2 2
            ∙ cong (pos 2 ℤ[ V ]·_) ec ∙ eb) ∙ ea }) (lift-half halves b) })
        (lift-half halves a) }) (lift-half halves y)

    kernel : (y : fst D) → isInKer d y → isInKer q y
    kernel y e = OddKernel.kill (fst L.C.project y) (exponent (fst L.C.project y))
      T.∣ 0 , T.map (λ { (z , r) → z , sym (L.triangle z)
        ∙ cong (fst L.C.project) r ∙ sym (GroupStr.·IdR (snd A₃) _) })
        (G.Ker-B→fib⊂Im-A→B 8 y e) ∣₁

    vanish : Halves → (y : fst D) → isInKer q y
    vanish halves y = T.rec (S.squash₂ _ _) (λ { (w , e) →
      compare d q kernel y (pos 8 ℤ[ D ]· w) (sym e) (homPresℤ· q w (pos 8) ∙ exponent (fst L.C.project w)) })
      (eighth halves y)

    reduce : Halves → ImageTwo
    reduce halves = L.C.Test.J.bound λ x zero → T.rec (S.squash₂ _ _)
      (λ { (y , e) → cong (fst sixfold) (sym e) ∙ vanish halves y })
      (L.Reduction.over x zero)

Witness = Σ[ h ∈ JamesTest.James ] Σ[ p ∈ JamesTest.Agreement h ] On.Halves h p

reduce : T.∥ Witness ∥₁ → ImageTwo
reduce = T.rec (isPropImageBound 2 (fst sixfold)) λ { (h , p , t) → On.reduce h p t }

complete = λ (w : T.∥ Witness ∥₁) → stable (reduce w)
