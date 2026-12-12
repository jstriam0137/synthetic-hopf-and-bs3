{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.BottomKernel where

-- In the relative collapse C, the S¹¹ cover is connected enough
-- to cover π₁₂ as well. Thus the kernel of the bottom S⁴ → F in
-- degree eleven has exponent at most two, without any Hopf data.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr)
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfKernel.AttachmentKernel using (post-surjective; post-injective)
open import StemThree.BoundTransfers using (group-surjection-bound)
import StemSeven.JamesBottomCover as Cover
import StemSeven.JamesBottomCollapse as B
open import StemSeven.JamesInteger using (bottom)
open import StemSeven.JamesBound using (twelve-eleven)
open import StemSeven.JamesDescent using (module Tiny)

X = π'Gr 10 (S₊∙ 4)
module U = GroupStr (snd X)
private
  Y = π'Gr 11 B.C
  module V = GroupStr (snd Y)
  δ = B.L.B→fib 10
  to = π'∘∙Hom 10 B.bottom-comparison
  inc = B.L.fib→A 10
  module W = GroupStr (snd (π'Gr 10 B.L.fib))
  cover = π'∘∙Hom 11 Cover.spherical-cover

  abstract
    exponent : (v : fst Y) → pos 2 ℤ[ Y ]· v ≡ V.1g
    exponent v = cong (v V.·_) (V.·IdR v) ∙ Tiny.square Y
      (group-surjection-bound cover (post-surjective 11 Cover.spherical-cover
        (isConnectedFunSubtr 13 1 _ Cover.cover-connected)) twelve-eleven) v

    triangle : (x : fst X) → fst inc (fst to x) ≡ fst bottom x
    triangle = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      cong ST.∣_∣₂ (sym (∘∙-assoc (fst , refl) B.bottom-comparison f) ∙ cong (_∘∙ f)
        (ΣPathP (refl , sym (rUnit refl))))

abstract
  twice : (x : fst X) → isInKer bottom x → pos 2 ℤ[ X ]· x ≡ U.1g
  twice x p = post-injective 10 B.bottom-comparison
    (isConnectedFunSubtr 13 1 _ B.bottom-comparison-connected) _
    (homPresℤ· to x (pos 2) ∙ T.rec (W.is-set _ _)
      (λ { (v , q) → cong (pos 2 ℤ[ π'Gr 10 B.L.fib ]·_) (sym q)
        ∙ sym (homPresℤ· δ v (pos 2)) ∙ cong (fst δ) (exponent v)
        ∙ IsGroupHom.pres1 (snd δ) })
      (B.L.Ker-fib→A⊂Im-B→fib 10 (fst to x) (triangle x ∙ p)))
