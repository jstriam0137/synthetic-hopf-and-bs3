{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenSixComparison where

-- One further mod-two column makes π₂₂ of the comparison fibre
-- free of involutions. Thus the entire boundary of π₂₅(S¹³)
-- lifts, while equality of two lifts is tested up to division by two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr; isConnectedPath)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import LoopDetection using (Mod)
open import FibreCohomology using (fibre)
open import ThreeByThree using (send; Period)
open import RelativeMultiple using (Killed)
open import StemSeven.TorsionTransfer using (inverse)
import NineJamesDetection as Detection
import SevenRestriction as R
import SixBinaryColumns
import SixBinaryHalves
import LoopCancellation
import SuspensionColumns as Columns
import OddJames as O
import BinaryEHPKernel
open IsGroupHom

A₆ = π'Gr 22 (S₊∙ 6)
A₇ = π'Gr 23 (S₊∙ 7)
Z = π'Gr 24 (S₊∙ 13)
E₆ = suspMapπ'Hom {A = S₊∙ 6} 22
module Cup = SixBinaryHalves.Cup

module On (h : Cup.James) (p : Cup.Agreement R.encode R.u h) where
  module J = SixBinaryHalves.On h p
  module G = J.G
  module F = J.I₀.F
  module L = BinaryEHPKernel.At (S₊∙ 6) (S₊∙ 12)
  module H = L.On h J.D.j (λ _ → refl) 21
  module V = L.L.Target 23
  module A = L.L.Source 22
  i = G.A→B 22
  d = compGroupHom V.down (F.B→fib 22)
  private
    c = isConnectedSubtr 4 13 J.I₀.connected
    abstract
      high : Mod 2 G.fib 23
      high U two = fibre (fst J.D.j) (isConnectedSubtr 3 4 J.D.first) U 23
        (isEquiv→isEmbedding (R.restriction (fst h) refl (fst J.D.j) (λ _ → refl) U 24
          (C.embedding 25 (SixBinaryColumns.On.columns h J.I₀.pulls U two ,
           C.vanishing 25 (N.away 2 0 10 refl)
             (subst (λ W → isContr S.∥ (R.V → W) ∥₂) (sym (O.On.sphere U 6 19)) (N.away 1 6 4 refl))
             (D.away 4 0 4 refl))))) (pt F.fib)
        where
        module C = Columns.For.On (S₊∙ 6) R.V
          (isConnectedSubtr 3 10 (isConnectedPath 13 (sphereConnected 13) _ _)) (fst h) U
        module N = R.On U
        module D = R.Domain.On U

      cancel : H.NoTwo
      cancel = LoopCancellation.For.cancel G.fib c 20 high

  abstract
    divide : (x : fst A₆) → isInKer i x →
      T.∥ Σ[ y ∈ fst A₆ ] isInKer i y × (pos 2 ℤ[ A₆ ]· y ≡ x) ∥₁
    divide x r = T.rec T.squash₁ (λ { (v , t) → T.map
      (λ { (u , w) → fst (G.fib→A 22) u , G.Im-fib→A⊂Ker-A→B 22 _ T.∣ u , refl ∣₁ ,
        sym (homPresℤ· (G.fib→A 22) u (pos 2)) ∙ cong (fst (G.fib→A 22)) w ∙ t })
        (Detection.For.halves G.fib c 20 high v) }) (G.Ker-A→B⊂Im-fib→A 22 x r)

    previous : (x : fst A₆) → isInKer E₆ x → isInIm d (fst i x)
    previous x t = T.map (λ { (v , q) → fst V.up v ,
      cong (fst (F.B→fib 22)) (Iso.ret (fst V.adj) v) ∙ q })
      (F.Ker-fib→A⊂Im-B→fib 22 (fst i x) (H.J.lower x
        ∙ cong (fst A.down) t ∙ pres1 (snd A.down)))

    killed : (x : fst A₆) → isInIm d (fst i x) → isInKer E₆ x
    killed x t = H.J.square x ∙ cong (fst A.up) (F.Im-B→fib⊂Ker-fib→A 22 _
      (T.map (λ { (v , q) → fst V.down v , q }) t)) ∙ pres1 (snd A.up)

  module Given (period : Killed 2 Z) where
    private module U = H.With cancel 1 0 period
    abstract
      lifts : (x : fst Z) → isInIm i (fst d x)
      lifts x = G.Ker-B→fib⊂Im-A→B 21 _ (cancel _ (send {n = 2} (compGroupHom d (G.B→fib 21)) x (period x)))

      twice : (x : fst A₆) → isInKer E₆ x → isInKer i (pos 2 ℤ[ A₆ ]· x)
      twice x p = homPresℤ· i x (pos 2) ∙ T.rec (S.squash₂ _ _) (λ { (v , t) →
        cong (pos 2 ℤ[ π'Gr 22 F.fib ]·_) (sym t) ∙ send {n = 2} d v (period v) }) (previous x p)

      exact : (x : fst A₇) → Period 2 A₇ x → isInKer H.H x → isInIm E₆ x
      exact x q r = U.descend 1 (inverse 1 2 1 1 refl) x r T.∣ 1π' 23 , pres1 (snd E₆) ∙ sym q ∣₁
