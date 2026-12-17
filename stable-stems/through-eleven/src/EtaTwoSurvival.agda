{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EtaTwoSurvival where

private
  module EtaTwoLift where
    -- The second coordinate vanishes under the incoming James boundary.
    -- Any E³(Hopf ∘ g) lifts through the two-letter stage by precomposing
    -- a single lift of η₄ with E²g and using the adjunction.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    open import Cubical.HITs.Susp using (toSuspPointed)
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
    open import Cubical.Homotopy.Group.LES using (module π'LES)
    open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; bot□)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
    open import SuspensionComposition using (iterate; raise; module Post)
    open import SevenFibreHopf using (module Adj)
    open import SuspendedEtaChain using (η₄)
    open import StemSeven.JamesEtaLift using (eta-lift)
    import JamesRimPrimaryLift as Stage
    import JamesTest
    open ST using (∣_∣₂)

    private
      module A = Adj (S₊∙ 4) 13
      unit = toSuspPointed (S₊∙ 4)
      entry = π'∘∙Hom 13 unit
      collapse = π'∘∙Hom 13 Stage.collapse
      read = π'∘∙Hom 13 Stage.read-word
      E = suspMapπ'Hom {A = S₊∙ 4} 13
      abstract
        agree : (v : π' 14 (S₊∙ 4)) → fst E v ≡ fst A.up (fst entry v)
        agree = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ∣_∣₂ (bot□ {A = S₊∙ 4} 13 u)

        lift-eta : (g : S₊∙ 14 →∙ S₊∙ 5) →
          T.∥ Σ[ v ∈ π' 14 Stage.stage ] fst collapse v ≡ ∣ η₄ ∘∙ g ∣₂ ∥₁
        lift-eta g = T.map (λ { (v , t) → ST.map (_∘∙ g) v ,
          over v ∙ cong (ST.map (_∘∙ g)) t }) eta-lift
          where
          over : (v : π' 5 Stage.stage) →
            fst collapse (ST.map (_∘∙ g) v) ≡ ST.map (_∘∙ g) (fst (Stage.Q.A→B 4) v)
          over = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
            cong ∣_∣₂ (sym (∘∙-assoc Stage.collapse u g))

    module On (h : JamesTest.James) (p : JamesTest.Agreement h) where
      module F = π'LES h
      d = compGroupHom A.down (F.B→fib 12)
      private
        H = F.A→B 13
        abstract
          triangle : (z : π' 14 Stage.stage) → fst H (fst read z) ≡ fst entry (fst collapse z)
          triangle = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ∣_∣₂
            (sym (∘∙-assoc h Stage.read-word u) ∙ cong (_∘∙ u) p ∙ ∘∙-assoc unit Stage.collapse u)

          kills : (g : S₊∙ 14 →∙ S₊∙ 5) → fst d (fst E ∣ η₄ ∘∙ g ∣₂) ≡ 1π' 13
          kills g = F.Im-A→B⊂Ker-B→fib 12 (fst A.down (fst E ∣ η₄ ∘∙ g ∣₂)) (T.map (λ { (v , t) → fst read v ,
            triangle v ∙ cong (fst entry) t ∙ sym (Iso.ret (fst A.adj) _)
              ∙ cong (fst A.down) (sym (agree ∣ η₄ ∘∙ g ∣₂)) }) (lift-eta g))

      abstract
        zero : (g : S₊∙ 12 →∙ S₊∙ 3) →
          fst d (fst (iterate 11 1 3) ∣ HopfMap ∘∙ g ∣₂) ≡ 1π' 13
        zero g = cong (fst d) (cong (fst E) (Post.natural 11 2 1 HopfMap 2 ∣ g ∣₂))
          ∙ kills (raise 11 2 2 g)

-- The two axes in the James fibre cannot both come from the
-- incoming boundary. The first does, so the second gives a nonzero
-- class in π₁₄(S³) for every choice of μ₃.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import TenthSuspensions using (A)
open import ThreeByThree using (send; Period)
open import MuClassification using (Candidate; module Candidate)
open import ThreeImage using (bottom)
open import TenthDescent using (to-seven)
open import EtaTwoFibre using (rise; next)
open import EtaTwoCoordinates using (u)
import EtaTwoCoordinates as Axes
import EtaTwoBottom
import EtaTwoFibre
import SeventhDetection as D
import NineGeometricKernel as N
import JamesTest
import StemSeven.RimRunJames as Pairs
open IsGroupHom using (pres1)

module At (c : Candidate) where
  module W = Axes.With c
  z = fst next W.y
  private
    abstract
      first : Period 2 (A 3) u
      first = send bottom N.b N.twice
      second : Period 2 (A 3) W.y
      second = send bottom (D.On.m c) (Candidate.twice c)

    module Compare (h : JamesTest.James) (p : JamesTest.Agreement h) where
      module L = EtaTwoFibre.On h p
      f = L.include
      abstract
        impossible : isInKer next W.y → ⊥
        impossible q = W.exclude (π'-comm 11 {A = L.F.fib}) L.d
          (EtaTwoLift.On.zero h p (Candidate.μ₃ c)) (fst f u) (fst f W.y)
          (send f u first) (send f W.y second)
          (λ e → D.first (cong (fst to-seven) (L.reflect u first e) ∙ pres1 (snd to-seven)))
          (λ e → D.On.second c (cong (fst to-seven) (L.reflect W.y second e) ∙ pres1 (snd to-seven)))
          (λ e → D.On.distinct c (cong (fst to-seven) (sym (L.agree u W.y first second e))))
          (L.incoming u EtaTwoBottom.first) (L.incoming W.y q)

  abstract
    nonzero : ¬ (z ≡ 1π' 14)
    nonzero q = T.rec isProp⊥ (λ { (h , p) → Compare.impossible h p q }) Pairs.extension

    twice : Period 2 (π'Gr 13 (S₊∙ 3)) z
    twice = send next W.y second
