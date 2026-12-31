{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenThirdKernel where

-- The fibre of ΩS³ → ΩS⁵ receives the preceding C₄ ⊕ C₂².
-- Its boundary kills the final plane by the involution lifting
-- theorem. In the first summand it must account for the double
-- in π₂₀(S³), whose suspension after the Hopf map vanishes.
open import Cubical.Foundations.Prelude hiding (lower; lift)
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import ThreeByThree using (send; Period)
open import ThirteenLow using (module Hopf)
open import JamesTest using (James; Agreement)
open import ThirdJamesMark using (module L)
open import SeventeenSuspension using (E²) renaming (G to A)
open import SeventeenSixExact using (A₅)
open import SeventeenThirdIntegral using (P; exponent)
open import EighteenThirdInput using (module At; embed)
open import KleinByKlein using (Model; two)
open import SplitKernel using (Klein)
open import PlaneExtension using (C₄)
open import CyclicPlaneKernel using (half; plane; line)
open import StemSeven.Cyclic120 using (module Chart)
open import UnstableClient using (four-three)
open import SuspendedEtaChain using (η₃)
open import SuspensionComposition using (module Post)
import StemSeven.EtaPre as Pre
import DivisibleKernelImage
import JamesConnectivity
import JamesEleventhColumn
import NineJamesDetection as Detection
import JamesInvolutionRead
import MooreJamesThird as Mono
import PeriodCharts as Periods
import CyclicPlaneKernel
open IsGroupHom

X = π'Gr 19 (S₊∙ 2)
E = suspMapπ'Hom {A = S₊∙ 2} 19
c₂ = π'-comm 18 {A = S₊∙ 2}
G = π'Gr 20 (S₊∙ 3)
c = π'-comm 19 {A = S₊∙ 3}
e = Hopf.chart 17
b = GroupEquiv→GroupHom e
post = compGroupHom b E

abstract
  binary : (x : fst A) → Period 2 G (fst post x)
  binary = S.elim (λ _ → S.isSetPathImplicit) λ u →
    cong (pos 2 ℤ[ G ]·_) (Post.natural 19 2 1 HopfMap 1 S.∣ u ∣₂)
      ∙ send {n = 2} (Pre.With.At.by u (S₊∙ 3)) S.∣ η₃ ∣₂ (Chart.period 1 _ four-three _)

  exp : (x : fst X) → Period 12 X x
  exp x = cong (pos 12 ℤ[ X ]·_) (sym (secEq (fst e) x))
    ∙ send {n = 12} b _ (exponent (invEq (fst e) x))

  four : (x : fst Model) → Period 4 Model x
  four = Periods.both {C₄} {Klein} 4 (Periods.period 3 1) (Periods.times {Klein} 2 2 two)

module On (h : James) (p : Agreement h) where
  module J = JamesEleventhColumn.On h p
  module F = J.F
  module D = J.G
  module U = L.With h J.D.X.j (λ _ → refl) 19
  module V = L.Target 20
  H = L.H h 19
  W = π'Gr 19 F.fib
  d = compGroupHom V.down (F.B→fib 19)
  i = D.A→B 19
  c₀ = JamesConnectivity.On.connected-four h p

  abstract
    divide : (x : fst X) → isInKer i x →
      T.∥ Σ[ y ∈ fst X ] isInKer i y × (pos 2 ℤ[ X ]· y ≡ x) ∥₁
    divide x r = T.rec T.squash₁ (λ { (v , t) → T.map
      (λ { (u , w) → fst (D.fib→A 19) u , D.Im-fib→A⊂Ker-A→B 19 _ T.∣ u , refl ∣₁ ,
        sym (homPresℤ· (D.fib→A 19) u (pos 2)) ∙ cong (fst (D.fib→A 19)) w ∙ t })
        (Detection.For.halves D.fib c₀ 17 J.twenty v) }) (D.Ker-A→B⊂Im-fib→A 19 x r)

    previous : (x : fst X) → isInKer E x → isInIm d (fst i x)
    previous x t = T.map (λ { (v , q) → fst V.up v ,
      cong (fst (F.B→fib 19)) (Iso.ret (fst V.adj) v) ∙ q })
      (F.Ker-fib→A⊂Im-B→fib 19 (fst i x) (U.lower x
        ∙ cong (fst (L.Source.down 19)) t ∙ pres1 (snd (L.Source.down 19))))

    lift : (x : fst A) → Period 2 A x → isInKer d (fst E² x)
    lift x r = T.rec (S.squash₂ _ _) (λ { (v , t) →
      F.Im-A→B⊂Ker-B→fib 19 _ T.∣ fst (L.Source.down 20) v ,
        sym (Iso.ret (fst V.adj) _) ∙ cong (fst V.down) t ∣₁ })
      (JamesInvolutionRead.At.lift-two 18 h p (Mono.Suspension.injective 19) x r)

  module With (a : GroupEquiv P A) where
    module R = At a
    inclusion = compGroupHom R.lower b
    axis = compGroupHom inclusion E
    axes = compGroupHom plane axis
    private
      f = compGroupHom inclusion i
      module Compare = DivisibleKernelImage.At c₂ i divide 3 2 exp
      direct = compGroupEquiv a e

      abstract
        inject : isInjective f
        inject x t = cong fst (sym (retEq (fst direct) (fst embed x))
          ∙ cong (invEq (fst direct)) (sym (snd (inverse 4 3 3 2 refl) X (fst inclusion x)
            (send {n = 4} inclusion x (four x)))
            ∙ cong (pos 3 ℤ[ X ]·_) (Compare.kernel _ t) ∙ rUnitℤ· X (pos 3) ∙ sym (pres1 (snd direct)))
          ∙ retEq (fst direct) (GroupStr.1g (snd P)))

        doubled : isInKer axis half
        doubled = homPresℤ· axis (fst line fone) (pos 2) ∙ binary (fst R.lower (fst line fone))

    abstract
      mono : (u : GroupEquiv Model A₅) →
        ((x : fst Klein) → fst (fst u) (fst plane x) ≡ fst E² (fst R.lower (fst plane x))) →
        isInjective axes
      mono u r = CyclicPlaneKernel.At.injective (compGroupHom (GroupEquiv→GroupHom u) d) f axis
        (isInjective→isMono f inject)
        (λ x t → T.map (λ { (v , s) → invEq (fst u) v , cong (fst d) (secEq (fst u) v) ∙ s })
          (previous (fst inclusion x) t))
        (λ x → cong (fst d) (r x) ∙ lift (fst R.lower (fst plane x))
          (send {n = 2} (compGroupHom plane R.lower) x (two x))) doubled

      killed : (x : fst Klein) → isInKer H (fst axes x)
      killed x = U.annihilate (fst inclusion (fst plane x))
