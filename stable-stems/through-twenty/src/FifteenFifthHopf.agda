{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenFifthHopf where

-- The two-primary image of H₅ is precisely the fourth-power
-- subgroup of the 8-torsion in π₂₀(S⁹). This identifies the
-- quotient generator independently of a Toda representative.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Data.Nat using (ℕ; _^_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm; 1π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import StemSeven.TorsionTransfer using (inverse)
open import ThreeByThree using (send; Period)
open import FiveFibre using (James; Agreement)
open import FibreCohomology using (down)
open import ChosenCharts using (module All)
open import RimProjection using (complete)
open import FifteenFifthInclusion using (module L; A₅; A₉; H)
open import FifteenFourthKernel using (A₄; E₄; comm; reduced; four; line; distinct; period; killed)
import FifteenFifthInclusion as Bottom
import MultipleLift
import FifthJamesHalves
import NineJamesDetection as Detection
import LoopCancellation
import TwoByEight
import EightBoundaryLine as Line
open IsGroupHom

c₉ = π'-comm 18 {A = S₊∙ 9}
module Nine = TwoByEight.On c₉ 62 503 refl (All.twenty-nine complete)
open Nine public using (q; live; twice)

module On (h : James) (p : Agreement h) where
  module J = FifthJamesHalves.On h p
  module F = J.F
  module D = J.G
  module U = L.With h J.I₀.j (λ _ → refl) 17 using (lower; square)
  module V = L.Target 18 using (adj; down; up)
  module M = L.Source 18 using (adj; down; up)
  W = π'Gr 17 F.fib
  i = D.A→B 17
  d = compGroupHom V.down (F.B→fib 17)
  private
    c = isConnectedSubtr 4 3 J.I₀.connected
    module N = Detection.For D.fib c using (halves)
    module C = LoopCancellation.For D.fib c 15
      (λ u t → down u 18 (down u 19 (down u 20 (J.high u t)))) using (cancel)
    cw = π'-comm 16 {A = F.fib}
    module Square = MultipleLift.By.Exact 2 (D.fib→A 17) i (D.B→fib 16)
      (D.Ker-A→B⊂Im-fib→A 17) (D.Im-fib→A⊂Ker-A→B 17)
      (D.Ker-B→fib⊂Im-A→B 16) (D.Im-A→B⊂Ker-B→fib 16)
      comm (N.halves 15 (λ u t → down u 18 (down u 19 (down u 20 (J.high u t))))) C.cancel
      using (square)

    abstract
      previous : (a : fst A₄) → isInKer E₄ a → isInIm d (fst i a)
      previous a t = T.map (λ { (v , r) → fst V.up v ,
        cong (fst (F.B→fib 17)) (Iso.ret (fst V.adj) v) ∙ r })
        (F.Ker-fib→A⊂Im-B→fib 17 (fst i a) (U.lower a
          ∙ cong (fst (L.Source.down 17)) t ∙ pres1 (snd (L.Source.down 17))))

      next : (a : fst A₄) → isInIm d (fst i a) → isInKer E₄ a
      next a t = U.square a ∙ cong (fst (L.Source.up 17))
        (F.Im-B→fib⊂Ker-fib→A 17 (fst i a) (T.map (λ { (v , r) → fst V.down v , r }) t))
        ∙ pres1 (snd (L.Source.up 17))

      zero : (x : fst A₅) → isInKer d (fst (H h) x)
      zero x = F.Im-A→B⊂Ker-B→fib 17 _ T.∣ fst M.down x ,
        sym (Iso.ret (fst V.adj) _) ∣₁

    module A = Line.At comm cw c₉ i d E₄ Square.square reduced previous next 63
      (inverse 8 63 7 55 refl) (inverse 63 2 32 1 refl) Nine.exponent line distinct killed period four
      using (module Point; fourth)
    module B = A.Point Nine.bound Nine.unit Nine.period Nine.live

  abstract
    image : (k : ℕ) (x : fst A₅) → Period (2 ^ k) A₉ (fst (H h) x) →
      T.∥ (fst (H h) x ≡ 1π' 20) ⊎ (fst (H h) x ≡ q) ∥₁
    image k x t = B.cases k _ t (zero x)

    cases : (k : ℕ) (x : fst A₅) → Period (2 ^ k) A₅ x →
      T.∥ (fst (H h) x ≡ 1π' 20) ⊎ (fst (H h) x ≡ q) ∥₁
    cases k x t = image k x (send {n = 2 ^ k} (H h) x t)

    hit : isInIm (H h) q
    hit = T.map (λ { (v , t) → fst M.up v ,
      cong (fst V.up) (cong (fst (F.A→B 18)) (Iso.ret (fst M.adj) v) ∙ t)
        ∙ Iso.sec (fst V.adj) q }) (F.Ker-B→fib⊂Im-A→B 17 (fst V.down q) (A.fourth Nine.unit Nine.period))
