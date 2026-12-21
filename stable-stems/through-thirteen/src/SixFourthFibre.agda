{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixFourthFibre where

-- The comparison S⁵ → fib(H₆) induces an injection on π₁₈.
open import Cubical.Foundations.Prelude hiding (lift)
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
import SixFourthColumn as Fourth
open import Cubical.Algebra.Group.Morphisms using (isInjective; isMono; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import SixHopfParity using (module L)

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
      through : C.Below 20
      through = (((((((((((I.through ,
        off 4 (N.away 0 8 0 refl) (N.away 0 3 5 refl) (Dom.away 1 3 0 refl)) , P.ten U) ,
        off 6 (N.away 1 0 8 refl) (N.away 0 5 3 refl) (Dom.away 2 0 3 refl)) ,
        off 7 (N.away 1 1 7 refl) (N.away 0 6 2 refl) (Dom.away 2 1 2 refl)) ,
        off 8 (N.away 1 2 6 refl) (N.away 0 7 1 refl) (Dom.away 2 2 1 refl)) ,
        off 9 (N.away 1 3 5 refl) (N.away 0 8 0 refl) (Dom.away 2 3 0 refl)) , P.fifteen U) ,
        off 11 (N.away 1 5 3 refl) (N.away 1 0 8 refl) (Dom.away 3 0 3 refl)) ,
        off 12 (N.away 1 6 2 refl) (N.away 1 1 7 refl) (Dom.away 3 1 2 refl)) ,
        off 13 (N.away 1 7 1 refl) (N.away 1 2 6 refl) (Dom.away 3 2 1 refl)) ,
        off 14 (N.away 1 8 0 refl) (N.away 1 3 5 refl) (Dom.away 3 3 0 refl)) ,
        Fourth.On.twenty h (SixClassification.On.pulls h p) U


  i = G.A→B 17
  private
    abstract
      acyclic : All G.fib 18
      acyclic U = fibre (fst D.j) (isConnectedSubtr 3 3 D.first) U 18
        (isEquiv→isEmbedding (R.restriction (fst h) refl (fst D.j) (λ _ → refl)
          U 19 (Range.C.embedding U 20 (Range.through U)))) (pt F.fib)

      high : isContr (π' 18 G.fib)
      high = detect 17 G.fib (isConnectedSubtr 3 6 D.second) acyclic

      low : isContr (π' 8 G.fib)
      low = detect 7 G.fib (isConnectedSubtr 3 6 D.second) λ U →
        down U 8 (down U 9 (down U 10 (down U 11 (down U 12 (down U 13
          (D.acyclic (SixClassification.On.comparison h p) U))))))

  abstract
    lift : isSurjective (G.A→B 8)
    lift x = G.Ker-B→fib⊂Im-A→B 7 x (isContr→isProp low _ _)

    mono : isMono i
    mono = isInjective→isMono i inj
      where
      inj : isInjective i
      inj a r = T.rec (S.squash₂ _ _) (λ { (v , t) → sym t
        ∙ cong (fst (G.fib→A 17)) (isContr→isProp high v (1π' 18))
        ∙ pres1 (snd (G.fib→A 17)) }) (G.Ker-A→B⊂Im-fib→A 17 a r)
