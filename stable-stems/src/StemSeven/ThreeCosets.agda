{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ThreeCosets where

-- Without a nonvanishing theorem for the degree-one boundary, the
-- relative coordinate still has at most three values after realization.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (lUnit; rCancel; cong-∙)
open import Cubical.Data.Int using (ℤ; pos; ·Comm)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; rUnitℤ·)
open import StemThree.FiniteFamilyBound using (ImageBound; isPropImageBound; image-via)
open import StemThree.GroupImageBound using (kernel-read)
open import StemThree.CyclicCoordinateBound using (coordinate-bound)
open import StemSeven.JamesInteger using (G; number; project; project-hom; output; word; number-zero)
open import StemSeven.JamesExplicitThree using (degree-three)
import StemSeven.JamesTop as T
import StemSeven.JamesBottomLift as J
import StemSeven.JamesResidual as R
import StemSeven.JamesCyclicImage as Cyclic

private
  open IsGroupHom
  open T.J₂ using (stage)
  module M = GroupStr (snd R.C.Q)
  module A = Cyclic.Argument number output number-zero

  -- The two collapse maps differ by exchanging the poles.  Adjust
  -- the base path once to compare their pointed homotopy fibres.
  swap : S₊ 8 → S₊ 8
  swap north = south
  swap south = north
  swap (merid x i) = merid x (~ i)

  agree : (v : fst stage) → fst J.collapse v ≡ swap (fst T.collapse v)
  agree (P.inl tt) = refl
  agree (P.inr x) = refl
  agree (P.push j i) = refl

  k : Path (S₊ 8) south north
  k = sym (merid (ptSn 7))

  convert : fst T.Top.fib → fst J.Q.fib
  convert (v , p) = v , agree v ∙ (cong swap p ∙ k)

  p₀ : Path (fst J.Q.fib) (convert (pt T.Top.fib)) (P.inl tt , k)
  p₀ = ΣPathP (refl , (sym (lUnit _) ∙ sym (lUnit _)))

  p₁ : Path (fst J.Q.fib) (P.inl tt , k) (pt J.Q.fib)
  p₁ i = snd T.J₂.bottom (~ i) , λ j → merid (ptSn 7) (~ (i ∨ j))

  change : T.Top.fib →∙ J.Q.fib
  change = convert , p₀ ∙ p₁

  triangle : project ∘∙ change ≡ (fst , refl)
  triangle = ΣPathP (refl ,
    (cong (_∙ snd project) (cong-∙ fst p₀ p₁ ∙ sym (lUnit _))
      ∙ rCancel (sym (snd project))))

  abstract
    commutes : (x : π' 11 T.Top.fib)
      → fst project-hom (fst (π'∘∙Hom 10 change) x) ≡ fst T.axis x
    commutes = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      cong ST.∣_∣₂ (sym (∘∙-assoc project change f) ∙ cong (_∘∙ f) triangle)

  -- Every element in the kernel of the top projection can be read
  -- using the integer coordinate on the relative homotopy group.
  lift-output : (x : π' 11 stage) → isInKer T.projection x → isInIm output (fst T.image x)
  lift-output x p = PT.map (λ { (y , eq) → fst (π'∘∙Hom 10 change) y ,
    cong (fst T.image) (commutes y ∙ eq) }) (T.Top.Ker-A→B⊂Im-fib→A 10 x p)

  module Relation (k : fst G) (three : fst number k ≡ pos 3) (null : isInKer word k) where
    killed : isInKer output k
    killed = cong (fst R.residual) null ∙ pres1 (snd R.residual)

    size : ImageBound 3 (fst output)
    size = coordinate-bound output number 2 k three killed {m = 1} λ l f →
      PT.∣ (λ _ → fzero) , (λ i j _ → number-zero (fst (f i)) (snd (f i))
        ∙ sym (number-zero (fst (f j)) (snd (f j)))) ∣₁

    -- Correct 3v by a multiple of the actual third attaching relation.
    annihilate : (v : fst G) → pos 3 ℤ[ R.C.Q ]· fst output v ≡ M.1g
    annihilate v = sym (homPresℤ· output v (pos 3))
      ∙ A.transfer (pos 3 ℤ[ G ]· v) (z ℤ[ G ]· k) coordinate
      ∙ homPresℤ· output k z ∙ cong (z ℤ[ R.C.Q ]·_) killed ∙ rUnitℤ· R.C.Q z
      where
      z : ℤ
      z = fst number v
      coordinate : fst number (pos 3 ℤ[ G ]· v) ≡ fst number (z ℤ[ G ]· k)
      coordinate = homPresℤ· number v (pos 3) ∙ sym (ℤ·≡· (pos 3) z)
        ∙ ·Comm (pos 3) z ∙ ℤ·≡· z (pos 3) ∙ cong (z ℤ[ ℤGroup ]·_) (sym three)
        ∙ sym (homPresℤ· number k z)

abstract
  three : ImageBound 3 (kernel-read T.image T.projection)
  three = image-via (kernel-read T.image T.projection) (fst output)
    (λ { (x , p) → lift-output x p }) (PT.rec (isPropImageBound 3 (fst output))
      (λ { (k , d , nul) → Relation.size k d nul }) degree-three)

  annihilate : (x : π' 11 stage) → isInKer T.projection x →
    pos 3 ℤ[ R.C.Q ]· fst T.image x ≡ M.1g
  annihilate x p = PT.rec2 (M.is-set _ _)
    (λ { (k , d , nul) (v , eq) → cong (pos 3 ℤ[ R.C.Q ]·_) (sym eq)
      ∙ Relation.annihilate k d nul v }) degree-three (lift-output x p)
