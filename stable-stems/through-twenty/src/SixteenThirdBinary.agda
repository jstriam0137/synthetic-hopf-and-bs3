{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenThirdBinary where

-- The two axes in π₁₉(S³) are the suspension of the unique
-- involution in π₁₈(S²) and μ₃σ₁₂. H₃ detects the second one.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T

private module SixteenJamesImage where
  -- The boundary sees the unique involution in π₁₇(S²), since its
  -- suspension vanishes. This leaves just the line of σ‴σ₁₂ in the
  -- Klein subgroup of π₁₉(S⁵) available to H₃.

  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties

  private module KleinBoundary where
    -- A marked boundary value and a nonzero marked kernel value
    -- exhaust a Klein subgroup. No choice of coordinates on the target
    -- of the boundary is needed.
    open import Cubical.Foundations.Isomorphism using (invIso)
    open import Cubical.Foundations.Equiv using (equivToIso)
    open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
    open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
    import Cubical.Data.Empty as Empty
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
    open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
    open import StemSeven.TorsionTransfer using (Comm; module Torsion)
    open import StemThree.FiniteFamilyBound
    open import StemThree.BoundTransfers using (isomorphism-bound; fin-bound)
    open import ThreeByThree using (Period)
    open import KleinKernel using (Klein)
    import BoundaryLine
    open IsGroupHom

    module On {Y Z : Group₀} (c : Comm Y) (d : GroupHom Y Z) where
      module A = Torsion Y c 2
      include : GroupHom A.group Y
      include = fst , makeIsGroupHom λ _ _ → refl
      g = compGroupHom include d

      module At (e : GroupEquiv Klein A.group) (m : fst Z)
        (live : ¬ (m ≡ GroupStr.1g (snd Z))) (hit : isInIm g m)
        (q : fst Y) (p : Period 2 Y q) (zero : isInKer d q) (nz : ¬ (q ≡ GroupStr.1g (snd Y))) where
        private
          module K = GroupStr (snd A.group)
          module V = GroupStr (snd Y)
          module W = GroupStr (snd Z)

          small : Bound 4 (fst A.group)
          small = isomorphism-bound (equivToIso (fst e))
            (isomorphism-bound (invIso (Iso-Fin×Fin-Fin· {2} {2})) (fin-bound 4))

          point : Fin 2 → fst Z
          point (0 , _) = W.1g
          point (1 , _) = m
          point (2 , ())
          unique : (i j : Fin 2) → point i ≡ point j → i ≡ j
          unique (0 , _) (0 , _) t = refl
          unique (0 , _) (1 , _) t = Empty.rec (live (sym t))
          unique (1 , _) (0 , _) t = Empty.rec (live t)
          unique (1 , _) (1 , _) t = refl
          unique (2 , ()) _ t
          unique _ (2 , ()) t

          reaches : (i : Fin 2) → isInIm g (point i)
          reaches = ℤ/2-elim {A = λ i → isInIm g (point i)} T.∣ K.1g , pres1 (snd g) ∣₁ hit

          module B = BoundaryLine.At {n = 2} g small point (λ {i} {j} → unique i j)
            reaches (q , p) zero (kerGroup≡ A.scale (cong (q V.·_) (sym (V.·IdR q)) ∙ p))
            (λ t → nz (cong fst t)) using (cases)

        abstract
          cases : (x : fst Y) → Period 2 Y x → isInKer d x → T.∥ (x ≡ V.1g) ⊎ (x ≡ q) ∥₁
          cases x r t = T.map (Sum.map (cong fst) (cong fst)) (B.cases (x , r) t)

  open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm; 1π')
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import StemSeven.TorsionTransfer using (inverse; module Torsion)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ThirdJamesMark using (module L)
  open import ThreeByThree using (send; Period)
  open import ThirteenLow using (module Hopf)
  open import JamesTest using (James; Agreement)
  open import SixteenMuSigma using (G; y; nonzero; module With)
  open import MuClassification using (Candidate)
  open import FourteenFifthBinary using (binary)
  open import FourteenOddDouble using (A₅)
  open import FourteenEpsilonAxis using (x)
  import MultipleLift
  import PrimeTransfer
  import JamesConnectivity
  import JamesNinthColumn
  import NineJamesDetection as Detection
  import LoopCancellation
  import FourteenThirdBinary as B
  import FourteenThirdIntegral as Third
  import FourteenFifthBounds as Bound
  import FifteenFirstSuspension as First
  import BinaryTorsionSequence

  import FourteenEpsilonAxis as Axis
  open IsGroupHom

  private
    X = π'Gr 16 (S₊∙ 2)
    c₂ = π'-comm 15 {A = S₊∙ 2}
    c₅ = π'-comm 17 {A = S₊∙ 5}
    e = Hopf.chart 14
    b = GroupEquiv→GroupHom e
    v = fst b x
    abstract
      pv : Period 2 X v
      pv = send {n = 2} b x B.twice

      live : ¬ (v ≡ 1π' 17)
      live p = Axis.nonzero (sym B.value ∙ cong (fst B.H)
        (sym (retEq (fst e) x) ∙ cong (invEq (fst e)) (p ∙ sym (pres1 (snd b)))
          ∙ retEq (fst e) (1π' 17)) ∙ pres1 (snd B.H))

      exp : (z : fst X) → Period 30 X z
      exp z = cong (pos 30 ℤ[ X ]·_) (sym (secEq (fst e) z))
        ∙ send {n = 30} b _ (Third.exponent (invEq (fst e) z))

  module On (h : James) (p : Agreement h) where
    module J = JamesNinthColumn.On h p
      using (module Cancellation; module D; module F; module G; acyclic)

    module D = J.G
    module U = L.With h J.D.X.j (λ _ → refl) 16 using (lower)
    module V = L.Target 17 using (adj; down; up)
    H = L.H h 17
    W = π'Gr 16 J.F.fib
    d = compGroupHom V.down (J.F.B→fib 16)
    i = D.A→B 16
    m = fst i v

    private
      c = JamesConnectivity.On.connected-four h p
      module N = Detection.For D.fib c using (halves)
      cw = π'-comm 15 {A = J.F.fib}
      module Square = MultipleLift.By.Exact 2 (D.fib→A 16) i (D.B→fib 15)
        (D.Ker-A→B⊂Im-fib→A 16) (D.Im-fib→A⊂Ker-A→B 16)
        (D.Ker-B→fib⊂Im-A→B 15) (D.Im-A→B⊂Ker-B→fib 15)
        c₂ (N.halves 14 J.acyclic) J.Cancellation.cancel using (square)
      module O = BinaryTorsionSequence.Odd 15 (inverse 2 15 1 7 refl) c₂ exp using (reduced)
      module P = PrimeTransfer.Along 2 c₂ cw i Square.square O.reduced using (reflect)
      module Q = BinaryTorsionSequence.Odd 3 (inverse 2 3 1 1 refl) c₅ Bound.five
        using (module Map; reduced)
      module D₀ = KleinBoundary.On c₅ d using (module At; g)

      abstract
        zero : (z : fst G) → isInKer d (fst H z)
        zero z = J.F.Im-A→B⊂Ker-B→fib 16 _ T.∣ fst (L.Source.down 17) z ,
          sym (Iso.ret (fst V.adj) _) ∣₁

        incoming : isInIm d m
        incoming = T.map (λ { (z , r) → fst V.up z ,
          cong (fst (J.F.B→fib 16)) (Iso.ret (fst V.adj) z) ∙ r })
          (J.F.Ker-fib→A⊂Im-B→fib 16 m (U.lower v
            ∙ cong (fst (L.Source.down 16)) (First.zero v) ∙ pres1 (snd (L.Source.down 16))))

        hits : isInIm D₀.g m
        hits = T.map (λ { (z , t) → z , cong fst t })
          (Q.Map.correct cw d (m , send {n = 2} i v pv) incoming)

    module At (s : Candidate) where
      module R = With s using (period; read; x)
      private
        module Line = D₀.At binary m (λ t → live (P.reflect v pv t)) hits y
          (cong (pos 2 ℤ[ A₅ ]·_) (sym (R.read h p)) ∙ send {n = 2} H R.x R.period)
          (cong (fst d) (sym (R.read h p)) ∙ zero R.x) nonzero using (cases)

      abstract
        image : (z : fst G) → Period 4 G z → T.∥ isInKer H z ⊎ (fst H z ≡ fst H R.x) ∥₁
        image z t = T.map (Sum.map (λ r → r) (_∙ sym (R.read h p)))
          (Line.cases (fst H z) (Q.reduced (fst H z)
            (sym (multiply A₅ (fst H z) 2 2) ∙ send {n = 4} H z t)) (zero z))

open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
open import PrimeTransfer using (Reduced)
open import JamesTest using (James; Agreement)
open import ReflectingJamesReadout using (james; comparison)
open import SixteenMuSigma using (G; y; nonzero; module With)
open import SixteenJamesKernel using (u; order; Bound)
open import MuClassification using (Candidate; exists)
open import KleinKernel using (Klein)
import SixteenJamesKernel as Ker

import BinaryPlane

c = π'-comm 17 {A = S₊∙ 3}
module Bit = Torsion G c 2

module At (bound : Bound) (s : Candidate) (h : James) (p : Agreement h) where
  module A = Ker.On h p bound
  module B = SixteenJamesImage.On.At h p s
  private module R = With s
  H = A.H

  private
    abstract
      live : ¬ isInKer H R.x
      live t = nonzero (sym (R.read h p) ∙ t)

      four : (x : fst G) → Period 2 G x → Period 4 G x
      four x t = multiply G x 2 2 ∙ cong (pos 2 ℤ[ G ]·_) t ∙ rUnitℤ· G (pos 2)

    module Line = BinaryPlane.At c H u R.x order R.period A.nonzero live A.killed
    module K = Line 2 order R.period (λ x t → A.inner x (four x t)) (λ x t → B.image x (four x t))
      using (chart; first; second)
    module P = Line 4 (four u order) (four R.x R.period) A.inner B.image using (exponent)

  chart : GroupEquiv Klein Bit.group
  chart = K.chart

  abstract
    first : fst (fst (fst chart) (fone , fzero)) ≡ u
    first = K.first

    second : fst (fst (fst chart) (fzero , fone)) ≡ R.x
    second = K.second

    reduced : Reduced 2 G
    reduced x t = P.exponent x (multiply G x 2 2 ∙ t)

abstract
  binary : Bound → T.∥ GroupEquiv Klein Bit.group ∥₁
  binary bound = T.map2 (λ s p → At.chart bound s james p) exists comparison

  reduced : Bound → Reduced 2 G
  reduced bound x t = T.rec2 (S.squash₂ _ _) (λ s p → At.reduced bound s james p x t)
    exists comparison
