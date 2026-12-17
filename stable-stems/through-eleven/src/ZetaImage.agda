{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ZetaImage where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isOfHLevelRetractFromIso)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; bot□; botᵣIso)
open import Cubical.Algebra.Group.Morphisms using (isSurjective; isInIm)
open import Cubical.Algebra.Group.MorphismProperties using
  (isPropIsSurjective; compGroupEquiv; invGroupIso; GroupIso→GroupEquiv)
open import StemSeven.Cyclic120 using (module Chart)
open import SuspensionComposition using (iterate)
open import SevenFibreHopf using (module Adj; module Source)
open import FibreCohomology using (fibre)
open import SixFibreDetection using (All; detect)
open import MarkedSixth using (sixth-stem)
import JamesCupLift
import SixRestriction as R
import FifthRange
import SixColumns
import SixClassification
import SixJames
import SixFibre
import TenthDescent
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq; secEq)
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; GroupEquiv; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (compSurjective; isInjective→isMono)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Functions.Embedding using (injEmbedding)
open import Cubical.Functions.Surjection using (isEmbedding×isSurjection→isEquiv)
open import SixHopfParity using (module L)
open import EleventhDescent using (A; B; C; E₅; E₆; to-seven)
open import ElevenHighKernel using (A₉; A₁₀; A₁₁; E₉; E₁₀)
open import ZetaDescent
open import NineNu using (wν; separate; killed; from-five)
import ElevenSevenKernel as Upper
import ZetaTail
open IsGroupHom

rise = iterate 16 5 3
through = iterate 15 4 5

private
  module U = GroupStr (snd B)
  module V = GroupStr (snd A₁₀)
  module R₆ = GroupStr (snd (π'Gr 16 (S₊∙ 11)))
  module AtFive (h : SixJames.James) (p : SixJames.Agreement h) where
    module D = SixFibre.On h (fst p)
    module P = SixColumns.On h (SixClassification.On.pulls h p)
    module H = D.F
    module K = D.G
    module Loop = Adj (S₊∙ 5) 15
    abstract
      acyclic : All K.fib 15
      acyclic U = fibre (fst D.j) (isConnectedSubtr 3 3 D.first) U 15
        (isEquiv→isEmbedding (R.restriction (fst h) refl (fst D.j) (λ _ → refl)
          U 16 (FifthRange.On.embedding (fst h) U (P.ten U) (P.fifteen U)))) (pt H.fib)

      small : isContr (π' 15 K.fib)
      small = detect 14 K.fib (isConnectedSubtr 3 6 D.second) acyclic
    module Edge = TenthDescent.Edge {X = S₊∙ 5} h D.j (λ _ → refl) 14
    read = L.H h 15
    e = fst (sixth-stem 3)

    abstract
      exact : (x : fst B) → isInKer read x → isInIm E₅ x
      exact x q = subst (isInIm E₅) (Iso.sec (fst Loop.adj) x)
        (Edge.factor small (fst Loop.down x)
          (isoFunInjective (fst (Adj.adj (S₊∙ 10) 15)) _ _
            (q ∙ sym (pres1 (snd (Adj.up (S₊∙ 10) 15))))))

      cases : (x : fst B) → isInKer read x ⊎ (fst read x ≡ fst e (1 , tt))
      cases x = at (invEq e (fst read x)) (secEq e _)
        where
        at : (i : Fin 2) → fst e i ≡ fst read x → isInKer read x ⊎ (fst read x ≡ fst e (1 , tt))
        at (0 , _) q = inl (sym q ∙ pres1 (snd (sixth-stem 3)))
        at (1 , _) q = inr (sym q)
        at (2 , ())

    -- A lift of the missing Whitehead class toggles the readout,
    -- but leaves the suspension to S¹⁰ unchanged.
    module Toggle (z : fst B) (t : fst rise z ≡ wν) where
      f = iterate 16 5 4
      abstract
        one : fst read z ≡ fst e (1 , tt)
        one = Sum.rec (λ r → Empty.rec (separate (T.map (λ { (v , q) → v ,
          cong (fst rise) q ∙ t }) (exact z r)))) (λ r → r) (cases z)

        hit : (y : fst B) → isInIm through (fst f y)
        hit y = Sum.rec (λ r → T.map (λ { (v , q) → v , cong (fst f) q }) (exact y r))
          (λ r → T.map (λ { (v , q) → v , cong (fst f) q ∙ pres· (snd f) y _
            ∙ cong (fst f y V.·_) (presinv (snd f) z ∙ cong V.inv (cong (fst E₉) t ∙ killed)
              ∙ GroupTheory.inv1g A₁₀) ∙ V.·IdR _ })
            (exact (y U.· U.inv z) (pres· (snd read) y _
              ∙ cong₂ R₆._·_ (r ∙ sym one) (presinv (snd read) z) ∙ R₆.·InvR _)))
          (cases y)

    abstract
      onto : isSurjective through
      onto x = T.rec T.squash₁ (λ { (z , t) → T.rec T.squash₁
        (λ { (y , q) → subst (isInIm through) q (Toggle.hit z t y) })
        (compSurjective rise E₉ onto-six-nine onto-nine x) }) (onto-six-nine wν)

abstract
  onto-five-ten : isSurjective through
  onto-five-ten = T.rec (isPropIsSurjective through)
    (λ { (h , p) → AtFive.onto h p }) SixJames.extension

  onto-five-eleven : isSurjective (iterate 15 4 6)
  onto-five-eleven = compSurjective through E₁₀ onto-five-ten onto-ten

  seven-nine : GroupEquiv C A₉
  seven-nine = (fst Upper.double , isEmbedding×isSurjection→isEquiv
    (injEmbedding (GroupStr.is-set (snd A₉)) (isInjective→isMono Upper.double Upper.injective)
      , onto-double)) , snd Upper.double

  ten-eleven : GroupEquiv A₁₀ A₁₁
  ten-eleven = (fst E₁₀ , isEmbedding×isSurjection→isEquiv
    (injEmbedding (GroupStr.is-set (snd A₁₁)) (isInjective→isMono E₁₀ ZetaTail.ten-mono)
      , onto-ten)) , snd E₁₀
