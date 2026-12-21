{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EvaluationFive where

-- The fibre of evaluation on self-maps, based at the identity, is
-- an iterated loop space up to translation. Its π₄ has exponent two.
-- Thus the degree-two map realizes through evaluation on S⁵.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism using (Iso; isoToPath)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.GroupPath using (GroupPath)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import UnstableClient using (nine-five)
open ST using (∣_∣₂)

X = S₊∙ 5
End : Pointed₀
End = (S₊ 5 → S₊ 5) , (λ x → x)
ev : End →∙ X
ev = (λ f → f (pt X)) , refl
module F = π'LES ev
A = π'Gr 4 X
twice = pos 2 ℤ[ A ]· ∣ idfun∙ X ∣₂

private
  B = π'Gr 3 F.fib
  U = (Ω^ 5) X
  abstract
    fibre : F.fib ≡ U
    fibre = let p = isoToPath (IsoSphereMapΩ {A = X} 5)
                a = idfun∙ X
      in (λ i → p i , transp (λ j → p (i ∧ j)) (~ i) a)
         ∙ sym (isHomogeneousPath _ (pt U) (transport p a))

    step : (n : ℕ) (Z : Pointed₀) → πGr n (Ω Z) ≡ πGr (suc n) Z
    step n Z = fst (GroupPath _ _) (GroupIso→GroupEquiv (GrIso-πΩ-π {A = Z} n))

    shift : B ≡ π'Gr 8 X
    shift = cong (π'Gr 3) fibre
      ∙ fst (GroupPath _ _) (GroupIso→GroupEquiv (π'Gr≅πGr 3 U))
      ∙ step 3 ((Ω^ 4) X) ∙ step 4 ((Ω^ 3) X) ∙ step 5 ((Ω^ 2) X)
      ∙ step 6 (Ω X) ∙ step 7 X
      ∙ sym (fst (GroupPath _ _) (GroupIso→GroupEquiv (π'Gr≅πGr 8 X)))

    two : (x : fst B) → pos 2 ℤ[ B ]· x ≡ GroupStr.1g (snd B)
    two = subst (λ G → (x : fst G) → pos 2 ℤ[ G ]· x ≡ GroupStr.1g (snd G))
      (sym shift) (Chart.period 1 (π'Gr 8 X) nine-five)

abstract
  realize : isInIm (F.A→B 4) twice
  realize = F.Ker-B→fib⊂Im-A→B 3 twice
    (homPresℤ· (F.B→fib 3) ∣ idfun∙ X ∣₂ (pos 2) ∙ two _)
