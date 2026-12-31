{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenSixBound where

-- The twenty-sixth column vanishes. The 2-primary part of
-- the incoming thirteenth stem has order two.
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

open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; zero; _^_)
open import Cubical.Data.Fin.Base using (Fin; fzero)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (rUnitℤ·)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv; GroupEquiv→GroupHom; makeIsGroupHom)
open import Cubical.Data.Int.Base using (pos)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.FiniteFamilyBound using (source-bound; isPropBound)
open import StemThree.BoundTransfers using (fin-bound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThirteenUpperCharts using (twenty-six-thirteen)
open import ChosenCharts using (C; _⊕_)
open import PeriodCharts using (period; along; both)
open import BinaryBounds using (Upper; module Along)
open import EighteenSixExact using (A₆; c₆; finite)
open import EighteenEightBound using (A₇; c₇)
import BinaryJamesRange
import BinaryReach

Z = π'Gr 25 (S₊∙ 13)
E₆ = suspMapπ'Hom {A = S₊∙ 6} 23
module Cup = SixBinaryHalves.Cup
private module Q = Along c₆ c₇ E₆

private
  e = twenty-six-thirteen
  x = GroupEquiv→GroupHom e
  v = GroupEquiv→GroupHom (invGroupEquiv e)
  proj : GroupHom Z (C 3)
  proj = compGroupHom v (fst , makeIsGroupHom (λ _ _ → refl))

  abstract
    six : Killed 6 Z
    six = along 6 e (both {C 3} {C 2} 6 (period 2 2) (period 1 3))

    odd : (r : ℕ) (u : Fin 3) → Period (2 ^ r) (C 3) u → u ≡ fzero
    odd zero u t = sym (GroupStr.·IdR (snd (C 3)) u) ∙ t
    odd (suc r) u t = odd r u (sym (snd (inverse 3 2 2 1 refl) (C 3) _ (period 2 1 _))
      ∙ cong (pos 2 ℤ[ C 3 ]·_) (sym (multiply (C 3) u 2 (2 ^ r)) ∙ t) ∙ rUnitℤ· (C 3) (pos 2))

    bit : (r : ℕ) (u : fst Z) → Period (2 ^ r) Z u → Σ[ i ∈ Fin 2 ] fst x (fzero , i) ≡ u
    bit r u t = snd (fst v u) , cong (λ j → fst x (j , snd (fst v u))) (sym (odd r _
      (send {n = 2 ^ r} proj u t))) ∙ secEq (fst e) u

module On (h : Cup.James) (p : Cup.Agreement R.encode R.u h) where
  private module J = SixBinaryHalves.On h p
  module G = J.G
  module F = J.I₀.F

  abstract
    high : Mod 2 G.fib 24
    high U two = fibre (fst J.D.j) (isConnectedSubtr 3 4 J.D.first) U 24
      (isEquiv→isEmbedding (R.restriction (fst h) refl (fst J.D.j) (λ _ → refl) U 25
        (C.embedding 26 ((SixBinaryColumns.On.columns h J.I₀.pulls U two ,
         C.vanishing 25 (N.away 2 0 10 refl)
           (subst (λ W → isContr S.∥ (R.V → W) ∥₂) (sym (O.On.sphere U 6 19)) (N.away 1 6 4 refl))
           (D.away 4 0 4 refl)) ,
         C.vanishing 26 (N.away 2 1 9 refl)
           (subst (λ W → isContr S.∥ (R.V → W) ∥₂) (sym (O.On.sphere U 6 20)) (N.away 1 7 3 refl))
           (D.away 4 1 3 refl))))) (pt F.fib)
      where
      module C = Columns.For.On (S₊∙ 6) R.V
        (isConnectedSubtr 3 10 (isConnectedPath 13 (sphereConnected 13) _ _)) (fst h) U
      module N = R.On U
      module D = R.Domain.On U

  module J₆ = BinaryJamesRange.At (S₊∙ 6) (S₊∙ 12) h J.D.j (λ _ → refl) 21
    (isConnectedSubtr 4 13 J.I₀.connected) high
  edge : Fin 2 → fst (π'Gr 23 F.fib)
  edge i = fst J₆.d (fst x (fzero , i))

  abstract
    cover : (r : ℕ) (u : fst A₆) → Period (2 ^ r) A₆ u → isInKer E₆ u →
      T.∥ Σ[ i ∈ Fin 2 ] edge i ≡ fst J₆.i u ∥₁
    cover r u t z = T.map (λ { (v , q , k , p) → let i , e = bit k v p in
      i , cong (fst J₆.d) e ∙ q }) (BinaryReach.lift
      (Cubical.Homotopy.Group.Base.π'-comm 24 {A = S₊∙ 13}) J₆.d r _
      (send {n = 2 ^ r} J₆.i u t) (J₆.previous u z) T.∣ 5 , six ∣₁)

    bound : Upper {A₇} 16 c₇ → Upper {A₆} 32 c₆
    bound small = J₆.Count.bound finite E₆ 16 2 edge (Q.via 16 small) cover (source-bound edge (fin-bound 2))

abstract
  upper : Upper {A₇} 16 c₇ → Upper {A₆} 32 c₆
  upper small r = T.rec (isPropBound _ _) (λ { (h , p) → On.bound h p small r })
    (Cup.extension R.encode R.one R.u R.letter)
