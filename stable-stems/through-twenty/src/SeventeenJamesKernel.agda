{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenJamesKernel where

-- The two axes on S⁵ in diagonal sixteen are E² of
-- involutions on S³. They lift through H₃, hence the James
-- fibre in the following degree maps injectively to ΩS³.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (module Torsion; inverse; module At)
open import ThreeByThree using (send; Period)
open import ThirteenLow using (module Hopf)
open import JamesTest using (James; Agreement)
open import ThirdJamesMark using (module L)
open import SeventeenSuspension using (G)
open import SixteenEntrance using (module Three; comparison; A₅)
open import SixteenLowCharts using (module Axes)
open import SixteenMuSigma using () renaming (G to G₃)
open import KleinKernel using (Klein)
import MultipleLift
import PrimeTransfer
import JamesConnectivity
import JamesTenthColumn
import NineJamesDetection as Detection
import BinaryTorsionSequence
import JamesInvolutionRead
import MooreJamesThird as Mono
import SixteenThirdBinary as Previous
open IsGroupHom

X = π'Gr 18 (S₊∙ 2)
E = suspMapπ'Hom {A = S₊∙ 2} 18
c₂ = π'-comm 17 {A = S₊∙ 2}
c = π'-comm 18 {A = S₊∙ 3}
e = Hopf.chart 16
b = GroupEquiv→GroupHom e
post = compGroupHom b E
include : GroupHom Previous.Bit.group G₃
include = fst , makeIsGroupHom (λ _ _ → refl)
basis = compGroupHom (GroupEquiv→GroupHom Axes.chart) include
axes = compGroupHom basis post

private
  abstract
    exp : (x : fst X) → Period 6 X x
    exp x = cong (pos 6 ℤ[ X ]·_) (sym (secEq (fst e) x))
      ∙ send {n = 6} b _ (Three.exponent (invEq (fst e) x))

module On (h : James) (p : Agreement h) where
  private
    module J = JamesTenthColumn.On h p using (module Cancellation; module D; module F; module G; acyclic)
  module F = J.F
  module D = J.G
  module U = L.With h J.D.X.j (λ _ → refl) 18
  module V = L.Target 19
  H = L.H h 18
  W = π'Gr 18 F.fib
  d = compGroupHom V.down (F.B→fib 18)
  i = D.A→B 18
  project = compGroupHom (F.fib→A 18) (L.Source.up 18)

  private
    c₀ = JamesConnectivity.On.connected-four h p
    module N = Detection.For D.fib c₀ using (halves)
    cw = π'-comm 17 {A = F.fib}
    module Square = MultipleLift.By.Exact 2 (D.fib→A 18) i (D.B→fib 17)
      (D.Ker-A→B⊂Im-fib→A 18) (D.Im-fib→A⊂Ker-A→B 18)
      (D.Ker-B→fib⊂Im-A→B 17) (D.Im-A→B⊂Ker-B→fib 17)
      c₂ (N.halves 16 J.acyclic) J.Cancellation.cancel using (square)
    module O = BinaryTorsionSequence.Odd 3 (inverse 2 3 1 1 refl) c₂ exp using (reduced)
    module P = PrimeTransfer.Along 2 c₂ cw i Square.square O.reduced
      using (module X; onto; reduce; reflect)

    abstract
      hit : (y : fst A₅) → isInIm (L.H h 19) y
      hit y = subst (isInIm (L.H h 19)) (secEq (fst comparison) y)
        (JamesInvolutionRead.At.lift-two 17 h p (Mono.Suspension.injective 18) (fst z) (snd z))
        where
        z : fst Previous.Bit.group
        z = invEq (fst comparison) y

      inject : isInjective project
      inject v r = T.rec (S.squash₂ _ _) (λ { (z , t) → sym t
         ∙ F.Im-A→B⊂Ker-B→fib 18 z (T.map (λ { (w , l) → fst (L.Source.down 19) w ,
             sym (Iso.ret (fst V.adj) _) ∙ cong (fst V.down) l ∙ Iso.ret (fst V.adj) z }) (hit (fst V.up z))) })
         (F.Ker-fib→A⊂Im-B→fib 18 v (isoFunInjective (fst (L.Source.adj 18)) _ _ (r ∙ sym (pres1 (snd (L.Source.up 18))))))

  abstract
    mono : isInjective axes
    mono x r = sym (retEq (fst Axes.chart) x)
      ∙ cong (invEq (fst Axes.chart)) (kerGroup≡ Previous.Bit.scale
        (sym (retEq (fst e) v) ∙ cong (invEq (fst e)) (P.reflect w t
          (inject (fst i w) (sym (U.square w) ∙ r)) ∙ sym (pres1 (snd b)))
          ∙ retEq (fst e) (1π' 19)) ∙ sym (pres1 (snd Axes.chart)))
      ∙ retEq (fst Axes.chart) (GroupStr.1g (snd Klein))
      where
      u : fst Previous.Bit.group
      u = fst (fst Axes.chart) x
      v : fst G₃
      v = fst u
      w : fst X
      w = fst b v
      t : Period 2 X w
      t = send {n = 2} b v (snd u)

    killed : (x : fst Klein) → isInKer H (fst axes x)
    killed x = U.annihilate (fst b (fst basis x))

    covers : (z : fst G) → Period 8 G z → isInKer H z → isInIm axes z
    covers z q t = T.rec T.squash₁ (λ { (v , r) → find-lift v
      (cong (fst (L.Source.up 18)) r ∙ Iso.sec (fst (L.Source.adj 18)) z) })
      (F.Ker-A→B⊂Im-fib→A 18 (fst (L.Source.down 18) z)
        (sym (Iso.ret (fst (L.Target.adj 18)) _) ∙ cong (fst (L.Target.down 18)) t ∙ pres1 (snd (L.Target.down 18))))
      where
      back : GroupHom P.X.group Previous.Bit.group
      back = At.restriction c₂ Previous.c (GroupEquiv→GroupHom (invGroupEquiv e)) 2
      take : (v : fst W) → fst project v ≡ z → (u : fst P.X.group) →
        fst i (fst u) ≡ v → Σ[ x ∈ fst Klein ] fst axes x ≡ z
      take v r u l = invEq (fst Axes.chart) a ,
        cong (fst post) (cong fst (secEq (fst Axes.chart) a))
          ∙ cong (fst E) (secEq (fst e) (fst u))
          ∙ U.square (fst u) ∙ cong (fst project) l ∙ r
        where
        a : fst Previous.Bit.group
        a = fst back u
      find-lift : (v : fst W) → fst project v ≡ z → isInIm axes z
      find-lift v r = T.map (λ { (u , l) → take v r u (cong fst l) })
        (P.onto (v , P.reduce 3 v (inject _ (homPresℤ· project v (pos 8)
          ∙ cong (pos 8 ℤ[ G ]·_) r ∙ q))))
