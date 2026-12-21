{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthOnto where

-- The image of the preceding boundary contains the four-element
-- kernel of E₅ on π₁₇(S⁵). Its source is itself of order four.
-- Thus the James invariant of every class in π₁₉(S⁶) vanishes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; isEquiv)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.Data.Nat.Base using (ℕ; _+_)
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
open import Cubical.Foundations.Equiv using (compEquiv; invEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Algebra.Group.Morphisms using (isInjective; isMono; isSurjective; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; isInjective→isMono)
import TwelfthLower
open TwelfthLower.AtSix using (E₅)
open import SixHopfParity using (module L)
open import EighthClassification using (eighth-stem)
open import StemThree.BoundTransfers using (group-equiv-bound; fin-bound)
import CyclicKernel
import TenthDescent
import TwelfthFifthImage
import BoundarySaturation

E = suspMapπ'Hom {A = S₊∙ 5} 17

private
  chart = compGroupEquiv (eighth-stem 1) (GroupIso→GroupEquiv (invGroupIso (Adj.adj (S₊∙ 10) 17)))
  small = group-equiv-bound chart (CyclicKernel.product (fin-bound 2) (fin-bound 2))
  four = invEquiv (isoToEquiv (Iso-Fin×Fin-Fin· {2} {2}))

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

    module Edge = TenthDescent.Edge {X = S₊∙ 5} h D.j (λ _ → refl) 16
    module Low = L.With h D.j (λ _ → refl) 16
    i = G.A→B 16
    d = F.B→fib 16
    abstract
      acyclic : All G.fib 17
      acyclic U = fibre (fst D.j) (isConnectedSubtr 3 3 D.first) U 17
        (isEquiv→isEmbedding (R.restriction (fst h) refl (fst D.j) (λ _ → refl)
          U 18 (Range.C.embedding U 19 (Range.through U)))) (pt F.fib)

      high : isContr (π' 17 G.fib)
      high = detect 16 G.fib (isConnectedSubtr 3 6 D.second) acyclic

    j : GroupHom (kerGroup E₅) (π'Gr 16 F.fib)
    j = (λ x → fst i (fst x)) , makeIsGroupHom (λ x y → pres· (snd i) (fst x) (fst y))

    abstract
      mono : isMono j
      mono {x} {y} q = kerGroup≡ E₅ (isInjective→isMono i inj {fst x} {fst y} q)
        where
        inj : isInjective i
        inj a r = T.rec (S.squash₂ _ _) (λ { (v , t) → sym t
          ∙ cong (fst (G.fib→A 16)) (isContr→isProp high v (1π' 17))
          ∙ pres1 (snd (G.fib→A 16)) }) (G.Ker-A→B⊂Im-fib→A 16 a r)

      hit : (x : fst (kerGroup E₅)) → isInIm d (fst j x)
      hit x = F.Ker-fib→A⊂Im-B→fib 16 (fst j x)
        (Low.lower (fst x) ∙ cong (fst (L.Source.down 16)) (snd x) ∙ pres1 (snd (L.Source.down 16)))

      injective : isInjective d
      injective x q = T.rec (S.squash₂ _ _) (λ e →
        BoundarySaturation.At.injective small (compEquiv four (fst e)) j mono d hit x q)
        TwelfthFifthImage.kernel

      onto : isSurjective E
      onto x = subst (isInIm E) (Iso.sec (fst (L.Source.adj 17)) x)
        (Edge.factor high (fst (L.Source.down 17) x)
          (injective _ (F.Im-A→B⊂Ker-B→fib 16 _ T.∣ fst (L.Source.down 17) x , refl ∣₁)))

abstract
  onto : isSurjective E
  onto x = T.rec T.squash₁ (λ { (h , p) → On.onto h p x }) SixJames.extension
