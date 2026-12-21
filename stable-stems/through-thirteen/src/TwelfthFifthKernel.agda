{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthFifthKernel where

-- Extend the integral comparison through degree 19.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; isEquiv)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnectedSubtr; isConnectedPath)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupIso; GroupIso→GroupEquiv)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import MarkedSeventh using (seventh-stem)
open import SevenFibreHopf using (module Adj)
open import FibreCohomology using (fibre; down)
open import SixFibreDetection using (All; detect)
open import SixRestriction using (V)
import SixRestriction as R
import OddJames as O
import SuspensionColumns as Columns
import SixColumns
import SixClassification
import SixJames
import SixFibre
open IsGroupHom
open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.Algebra.Group.Morphisms using (isInIm)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
import TwelfthLower
open TwelfthLower.AtSix using (A; B; Y; E₅)
open import SixHopfParity using (module L)
open import EighthClassification using (eighth-stem)
open import ThreeByThree using (send; Period)
import TenthDescent
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupEquiv)
open import EighthClassification using (C₂)

private
  module Cy = Chart 239 Y (seventh-stem 2)
  Z = Ω (S₊∙ 11)
  W = π'Gr 17 Z
  chart = compGroupEquiv (eighth-stem 1) (GroupIso→GroupEquiv (invGroupIso (Adj.adj (S₊∙ 10) 17)))
  abstract
    two : (x : fst W) → Period 2 W x
    two x = let y = invEq (fst chart) x in
      subst (Period 2 W) (secEq (fst chart) x)
        (send {n = 2} (GroupEquiv→GroupHom chart) y (≡-× (Chart.period 1 C₂ idGroupEquiv (fst y)) (Chart.period 1 C₂ idGroupEquiv (snd y))))

  module On (h : SixJames.James) (p : SixJames.Agreement h) where
    module D = SixFibre.On h (fst p)
    module F = D.F
    module G = D.G
    module P = SixColumns.On h (SixClassification.On.pulls h p)
    module Range (U : AbGroup ℓ-zero) where
      module C = Columns.For.On (S₊∙ 5) V
        (isConnectedSubtr 3 8 (isConnectedPath 11 (sphereConnected 11) _ _)) (fst h) U
      module I = C.Initial 8 (isConnectedσ 4 {A = S₊∙ 5} (sphereConnected 5))
        (isConnectedSubtr 10 1 (isConnectedPath 11 (sphereConnected 11) _ _))
      module N = R.On U
      module Dom = R.Domain.On U

      off : (n : ℕ) → isContr (N.H (5 + n)) → isContr (N.H n)
        → isContr (Dom.H (5 + n)) → isEquiv (C.column (5 + n))
      off n a b = C.vanishing (5 + n) a (subst (λ Z → isContr S.∥ (V → Z) ∥₂)
        (sym (O.On.sphere U 5 n)) b)

      abstract
        through : C.Below 19
        through = ((((((((((I.through ,
          off 4 (N.away 0 8 0 refl) (N.away 0 3 5 refl) (Dom.away 1 3 0 refl)) , P.ten U) ,
          off 6 (N.away 1 0 8 refl) (N.away 0 5 3 refl) (Dom.away 2 0 3 refl)) ,
          off 7 (N.away 1 1 7 refl) (N.away 0 6 2 refl) (Dom.away 2 1 2 refl)) ,
          off 8 (N.away 1 2 6 refl) (N.away 0 7 1 refl) (Dom.away 2 2 1 refl)) ,
          off 9 (N.away 1 3 5 refl) (N.away 0 8 0 refl) (Dom.away 2 3 0 refl)) , P.fifteen U) ,
          off 11 (N.away 1 5 3 refl) (N.away 1 0 8 refl) (Dom.away 3 0 3 refl)) ,
          off 12 (N.away 1 6 2 refl) (N.away 1 1 7 refl) (Dom.away 3 1 2 refl)) ,
          off 13 (N.away 1 7 1 refl) (N.away 1 2 6 refl) (Dom.away 3 2 1 refl)) ,
          off 14 (N.away 1 8 0 refl) (N.away 1 3 5 refl) (Dom.away 3 3 0 refl)

    module Edge = TenthDescent.Edge {X = S₊∙ 5} h D.j (λ _ → refl) 15
    module Low = L.With h D.j (λ _ → refl) 16
    H = L.H h 16
    i = G.A→B 16
    d = F.B→fib 16
    abstract
      acyclic : All G.fib 17
      acyclic U = fibre (fst D.j) (isConnectedSubtr 3 3 D.first) U 17
        (isEquiv→isEmbedding (R.restriction (fst h) refl (fst D.j) (λ _ → refl)
          U 18 (Range.C.embedding U 19 (Range.through U)))) (pt F.fib)

      low : isContr (π' 16 G.fib)
      low = detect 15 G.fib (isConnectedSubtr 3 6 D.second) (λ U → down U 16 (acyclic U))

      high : isContr (π' 17 G.fib)
      high = detect 16 G.fib (isConnectedSubtr 3 6 D.second) acyclic

      multiple : (x : fst B) → isInIm E₅ (pos 240 ℤ[ B ]· x)
      multiple x = exact _ (homPresℤ· H x (pos 240) ∙ Cy.period _)
        where
        exact : (x : fst B) → isInKer H x → isInIm E₅ x
        exact x p = subst (isInIm E₅) (Iso.sec (fst (L.Source.adj 16)) x)
          (Edge.factor low (fst (L.Source.down 16) x)
            (sym (Iso.ret (fst (L.Target.adj 16)) _) ∙ cong (fst (L.Target.down 16)) p
              ∙ pres1 (snd (L.Target.down 16))))

      killed : (x : fst A) → isInKer E₅ x → Period 2 A x
      killed x q = T.rec (S.squash₂ _ _) (λ { (v , t) → sym t
        ∙ cong (fst (G.fib→A 16)) (isContr→isProp high v (1π' 17)) ∙ pres1 (snd (G.fib→A 16)) })
        (G.Ker-A→B⊂Im-fib→A 16 _ (homPresℤ· i x (pos 2)
          ∙ T.rec (S.squash₂ _ _) (λ { (v , t) → cong (pos 2 ℤ[ π'Gr 16 F.fib ]·_) (sym t)
            ∙ send {n = 2} d v (two v) })
            (F.Ker-fib→A⊂Im-B→fib 16 (fst i x)
              (Low.lower x ∙ cong (fst (L.Source.down 16)) q ∙ pres1 (snd (L.Source.down 16))))))

abstract
  multiple : (x : fst B) → isInIm E₅ (pos 240 ℤ[ B ]· x)
  multiple x = T.rec T.squash₁ (λ { (h , p) → On.multiple h p x }) SixJames.extension

  killed : (x : fst A) → isInKer E₅ x → Period 2 A x
  killed x q = T.rec (S.squash₂ _ _) (λ { (h , p) → On.killed h p x q }) SixJames.extension

open import Cubical.Algebra.Group.Morphisms using (Ker)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import StemThree.FiniteFamilyBound using (Bound; isPropBound)
open import StemThree.BoundTransfers using (group-equiv-bound; fin-bound)
import CyclicKernel

private
  module Size (h : SixJames.James) (p : SixJames.Agreement h) where
    open On h p
    module J = L.Degree h D.j (λ _ → refl) 16 (SixFibre.Along.inclusion D.j 15 low high)

    four : Bound 4 (Ker E₅)
    four l f = T.rec T.squash₁ (λ v → T.map
      (λ { (c , r) → c , λ i j p → Σ≡Prop (λ _ → S.squash₂ _ _)
        (sym (snd (v i)) ∙ cong (fst J.boundary) (r i j p) ∙ snd (v j)) })
      (group-equiv-bound (eighth-stem 1) (CyclicKernel.product (fin-bound 2) (fin-bound 2))
        l (λ i → fst (v i))))
      (StemThree.FiniteFamilyBound.finite-choice (λ i → J.previous (fst (f i)) (snd (f i))))

abstract
  kernel-bound : Bound 4 (Ker E₅)
  kernel-bound = T.rec (isPropBound _ _) (λ { (h , p) → Size.four h p }) SixJames.extension
