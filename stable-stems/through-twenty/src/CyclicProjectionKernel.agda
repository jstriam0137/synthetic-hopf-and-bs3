{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module CyclicProjectionKernel where

-- For a cyclic source, seeing an element of exact order m
-- in the image forces every element of the kernel to be
-- an m-fold multiple. The element need not be primitive in
-- the ambient target.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int using (ℤ; pos; ·Comm)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·; rUnitℤ·; rUnitℤ·ℤ; ℤ·≡·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.CyclicPower using (module Generated)
open import StemThree.CyclicCoordinateBound using (modulo; modulo-zero-multiple)
open import ThreeByThree using (Period)
open IsGroupHom

Cyclic : Group₀ → Type₀
Cyclic D = T.∥ Σ[ t ∈ fst D ] ((x : fst D) → T.∥ Σ[ k ∈ ℤ ] x ≡ k ℤ[ D ]· t ∥₁) ∥₁

module Along {D A : Group₀} (c : Comm D) (p : GroupHom D A)
  (d : ℕ) (u : fst A) (order : Period (suc (suc d)) A u)
  (inject : isInjective (Generated.hom A u (suc d) order)) (hit : isInIm p u)
  (cyclic : Cyclic D) where
  private
    module A = GroupStr (snd A)
    module V = Generated A u (suc d) order
    m = pos (suc (suc d))
    scale = Torsion.scale D c (suc (suc d))
    powers : fst D → GroupHom ℤGroup D
    powers x = (_ℤ[ D ]· x) , makeIsGroupHom (distrℤ· D x)

    abstract
      exchange : (x : fst D) (n k : ℤ) →
        n ℤ[ D ]· (k ℤ[ D ]· x) ≡ k ℤ[ D ]· (n ℤ[ D ]· x)
      exchange x n k = sym (homPresℤ· (powers x) k n)
        ∙ cong (fst (powers x)) (sym (ℤ·≡· n k) ∙ ·Comm n k ∙ ℤ·≡· k n)
        ∙ homPresℤ· (powers x) n k

      detects : (n : ℤ) → n ℤ[ A ]· u ≡ A.1g → isInKer (modulo (suc d)) n
      detects n h = inject _ (cong (fst V.hom)
        (sym (cong (fst (modulo (suc d))) (rUnitℤ·ℤ n)) ∙ homPresℤ· (modulo (suc d)) (pos 1) n)
        ∙ homPresℤ· V.hom _ n ∙ cong (n ℤ[ A ]·_) (A.·IdR u) ∙ h)

      multiple : (x : fst D) (n : ℤ) → isInKer (modulo (suc d)) n →
        Σ[ z ∈ fst D ] m ℤ[ D ]· z ≡ n ℤ[ D ]· x
      multiple x n a = let k , e = modulo-zero-multiple (suc d) n a
        in k ℤ[ D ]· x , homPresℤ· scale x k ∙ sym (homPresℤ· (powers x) m k)
          ∙ cong (fst (powers x)) (sym (ℤ·≡· k m) ∙ e)

  abstract
    divide : (x : fst D) → isInKer p x → T.∥ Σ[ z ∈ fst D ] m ℤ[ D ]· z ≡ x ∥₁
    divide x h = T.rec2 T.squash₁ (λ { (t , g) (y , q) → T.map2
      (λ { (n , a) (k , b) → subst (λ w → Σ[ z ∈ fst D ] m ℤ[ D ]· z ≡ w) (sym a)
        (multiple t n (detects n (cong (n ℤ[ A ]·_) (sym q)
          ∙ sym (homPresℤ· p y n)
          ∙ cong (fst p) (cong (n ℤ[ D ]·_) b ∙ exchange t n k ∙ cong (k ℤ[ D ]·_) (sym a))
          ∙ homPresℤ· p x k ∙ cong (k ℤ[ A ]·_) h ∙ rUnitℤ· A k))) }) (g x) (g y) }) cyclic hit
