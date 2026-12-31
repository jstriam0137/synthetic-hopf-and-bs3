{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdCubicLine where

-- The exact sequence of H₃ on ΩS³. The boundary on π₁₈(S⁷)
-- has image of order three at 3. Thus 3 E² ζ₅ has a unique
-- order-three lift to π₁₈(S³).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (inverse; module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import RelativeMultiple using (Killed)
open import ThreeByThree using (send; Period)
open import ThirdCubicInvariant using (James)
open import ThirdCubicBridge using (Bridge; Extended)
open import ThirdCubicDescent using (Charts; module Given; module Three; module Seven; Y; Z)
open import ThirdCubicBottom using (H)
open import ThirdCubicValue using (Element; E²; module On)
open import ThirdCubicRegular using (Five; Upper)
import ThirdCubicRegular
import DoubleSuspensionBoundary
import CubicImageKernel
open IsGroupHom

G = π'Gr 17 (S₊∙ 3)
B = π'Gr 16 Z
comm = π'-comm 16 {A = S₊∙ 3}
module Primary = Torsion G comm 3

module Data (c : Charts) (m : Element) (five : Killed 2 Five) (upper : Killed 6 Upper)
  (nineteen : isContr (π' 19 (S₊∙ 7))) where
  open Element m using (ζ; nine; seven; exponent)
  module A = Given c
  start = fst E² ζ
  t = fst (Seven.down 16) start

  module At (full-seven : ¬ Period 3 H start)
    (h : James) (e : Extended h) (u : S₊∙ 5 →∙ Bridge.X (Extended.basic e))
    (p : fst (A.At.g h (Extended.basic e)) S.∣ u ∣₂ ≡ A.α) where
    private module J = π'LES h
    module F = ThirdCubicRegular.On m five upper h e using (cancel; divide)
    module N = On.Boundary c m h (Extended.basic e) u p
      using (D; equation; i; nine-z; on-image; order; z)
    module D = DoubleSuspensionBoundary.On {X = S₊∙ 7} h using (exact; δ)
    f = compGroupHom (J.fib→A 16) (Three.up 16)
    g = compGroupHom (Three.down 16) (J.A→B 16)
    d = J.B→fib 15

    private
      abstract
        inject : isInjective f
        inject x k = T.rec (S.squash₂ _ _) (λ { (v , t) → sym t
          ∙ cong (fst (D.δ 16)) (isContr→isProp nineteen v _) ∙ pres1 (snd (D.δ 16)) })
          (D.exact 16 x (sym (Iso.ret (fst (Three.adj 16)) _)
            ∙ cong (fst (Three.down 16)) k ∙ pres1 (snd (Three.down 16))))

        exact-G : (x : fst G) → isInKer g x → isInIm f x
        exact-G x k = T.map (λ { (z , a) → z , cong (fst (Three.up 16)) a
          ∙ Iso.sec (fst (Three.adj 16)) x }) (J.Ker-A→B⊂Im-fib→A 16 _ k)

        zero-G : (x : fst G) → isInIm f x → isInKer g x
        zero-G x a = J.Im-fib→A⊂Ker-A→B 16 _ (T.map (λ { (v , r) → v ,
          sym (Iso.ret (fst (Three.adj 16)) _) ∙ cong (fst (Three.down 16)) r }) a)

        exact-B : (x : fst B) → isInKer d x → isInIm g x
        exact-B x k = T.map (λ { (v , r) → fst (Three.up 16) v ,
          cong (fst (J.A→B 16)) (Iso.ret (fst (Three.adj 16)) v) ∙ r }) (J.Ker-B→fib⊂Im-A→B 15 x k)

        zero-B : (x : fst B) → isInIm g x → isInKer d x
        zero-B x a = J.Im-A→B⊂Ker-B→fib 15 _ (T.map (λ { (v , r) → fst (Three.down 16) v , r }) a)

        raised : Period 9 B t
        raised = send {n = 9} (compGroupHom E² (Seven.down 16)) ζ nine

        full-t : ¬ Period 3 B t
        full-t a = full-seven (subst (Period 3 H) (Iso.sec (fst (Seven.adj 16)) start)
          (send {n = 3} (Seven.up 16) t a))

        cover : (x : fst B) → Period 9 B x → Σ[ n ∈ ℕ ] pos n ℤ[ B ]· t ≡ x
        cover x r = let n , a = seven (fst (Seven.up 16) x) (send {n = 9} (Seven.up 16) x r)
          in n , sym (homPresℤ· (Seven.down 16) start (pos n))
            ∙ cong (fst (Seven.down 16)) a ∙ Iso.ret (fst (Seven.adj 16)) x

        bounded : (x : fst B) → Period 504 B x
        bounded x = subst (Period 504 B) (Iso.ret (fst (Seven.adj 16)) x)
          (send {n = 504} (Seven.down 16) _ (exponent (fst (Seven.up 16) x)))

        third : Period 3 N.D (fst d t)
        third = N.on-image _ (send {n = 9} d t raised)
          (D.exact 15 _ (J.Im-B→fib⊂Ker-fib→A 15 _ T.∣ t , refl ∣₁))

      w = pos 3 ℤ[ N.D ]· N.z
      abstract
        in-image : isInIm d w
        in-image = J.Ker-fib→A⊂Im-B→fib 15 w (homPresℤ· N.i N.z (pos 3)
          ∙ zero)
          where
          zero : Period 3 (π'Gr 15 Y) (fst N.i N.z)
          zero = sym (Iso.ret (fst (Three.adj 15)) _) ∙ cong (fst (Three.down 15))
            (homPresℤ· (Three.up 15) _ (pos 3) ∙ cong (pos 3 ℤ[ ThirdCubicDescent.G ]·_)
              (sym (N.equation ζ)) ∙ On.period c m) ∙ pres1 (snd (Three.down 15))

        live : ¬ (isInKer d t)
        live null = N.order (T.rec (S.squash₂ _ _) (λ { (v , r) → sym
          (snd (inverse 3 56 2 37 refl) N.D w (sym (multiply N.D N.z 3 3) ∙ N.nine-z))
          ∙ cong (pos 2 ℤ[ N.D ]·_) (cong (pos 56 ℤ[ N.D ]·_) (sym r)
            ∙ sym (homPresℤ· d v (pos 56))
            ∙ erase (pos 56 ℤ[ B ]· v) (sym (multiply B v 9 56) ∙ bounded v)) ∙ rUnitℤ· N.D _ }) in-image)
          where
          erase : (x : fst B) → Period 9 B x → isInKer d x
          erase x a = let n , p = cover x a in cong (fst d) (sym p) ∙ homPresℤ· d t (pos n)
            ∙ cong (pos n ℤ[ N.D ]·_) null ∙ rUnitℤ· N.D _

    module Result = CubicImageKernel.From comm (π'-comm 15 {A = Z}) f g d inject
      exact-G zero-G exact-B zero-B F.divide F.cancel t raised full-t cover third live
      using (chart; generates; mark; nonzero; period; reduced; unique-lift; α)
    open Result public using (unique-lift; α; period; mark; nonzero; reduced; generates; chart)
