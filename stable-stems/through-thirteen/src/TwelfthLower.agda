{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthLower where

-- Descent from S⁹ through the octonionic splitting and two James fibres.

module Middle where
  -- Two successive suspensions are equivalences in stem twelve.
  -- At S⁷ use the Hopf splitting. At S⁸ the two adjacent columns
  -- in the first James attachment are both zero.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using
    (GroupEquiv; BijectionIso; IsGroupHom; isInjective; isSurjective)
  open import Cubical.Algebra.Group.MorphismProperties using
    (BijectionIsoToGroupEquiv; compGroupEquiv; isMono→isInjective)
  open import StableStems.Vanishing using (fourth-stem; fifth-stem)
  open import BS3OctonionicProjection using (projection)
  import OctonionicSplitting as Oct
  import JamesSuspension as James
  open IsGroupHom using (pres1)

  A₇ = π'Gr 18 (S₊∙ 7)
  A₈ = π'Gr 19 (S₊∙ 8)
  A₉ = π'Gr 20 (S₊∙ 9)
  E₇ = suspMapπ'Hom {A = S₊∙ 7} 18
  E₈ = suspMapπ'Hom {A = S₊∙ 8} 19

  private
    module J = James.Next 6 17
    module R = J.InRange (3 , refl) (2 , refl)
    module B = GroupStr (snd A₈)
    e = fst (Oct.splitting 18)
    post = π'∘∙Hom 19 projection

    abstract
      tail : (d : fst A₇) → fst e (1π' 20 , d) ≡ fst E₇ d
      tail d = Oct.formula 18 (1π' 20) d
        ∙ cong (B._· fst E₇ d) (pres1 (snd post)) ∙ B.·IdL _

      seven-inj : isInjective E₇
      seven-inj = isMono→isInjective E₇ λ {x} {y} p →
        cong snd (sym (retEq e _) ∙ cong (invEq e)
          (tail x ∙ p ∙ sym (tail y)) ∙ retEq e _)

      seven-onto : isSurjective E₇
      seven-onto x = T.∣ snd (invEq e x) , sym (tail _) ∙
        cong (λ z → fst e (z , snd (invEq e x)))
          (isContr→isProp (fifth-stem 8) _ _) ∙ secEq e x ∣₁

      eight-inj : isInjective E₈
      eight-inj x p = T.rec (ST.squash₂ _ _) (λ { (v , q) → sym q
        ∙ cong (fst J.Current.attaching) (isContr→isProp (fifth-stem 8) v (1π' 20))
        ∙ pres1 (snd J.Current.attaching) })
        (J.Current.preimage (2 , refl) (1 , refl) x p)

      eight-onto : isSurjective E₈
      eight-onto = R.onto (λ v _ → isContr→isProp (fourth-stem 9) v _)

    b₇ : BijectionIso A₇ A₈
    BijectionIso.fun b₇ = E₇
    BijectionIso.inj b₇ = seven-inj
    BijectionIso.surj b₇ = seven-onto

    b₈ : BijectionIso A₈ A₉
    BijectionIso.fun b₈ = E₈
    BijectionIso.inj b₈ = eight-inj
    BijectionIso.surj b₈ = eight-onto

  seven : GroupEquiv A₇ A₈
  seven = BijectionIsoToGroupEquiv b₇

  eight : GroupEquiv A₈ A₉
  eight = BijectionIsoToGroupEquiv b₈

  double : GroupEquiv A₇ A₉
  double = compGroupEquiv seven eight

module AtSix where
  -- The James boundary out of π₁₈(S¹¹) detects parity, since the
  -- preceding suspension has a nonzero kernel. Every double can be
  -- lifted by a composite whose suspension is zero.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Equiv using (invEq; secEq; isEquiv)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
  open import Cubical.Data.Nat.Base using (ℕ; _+_)
  open import Cubical.Data.Int.Base using (ℤ; pos)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Empty as Empty
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Connected using (isConnectedSubtr; isConnectedPath)
  open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.AbGroup.Base using (AbGroup)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.TorsionTransfer using (module Torsion)
  open import StemSeven.Cyclic120 using (module Chart)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import StableStems.Range using (module Stem)
  open import StableStems.Vanishing using (fifth-stem)
  open import MarkedSeventh using (seventh-stem)
  open import FibreCohomology using (fibre; down)
  open import SixFibreDetection using (All; detect)
  open import SixRestriction using (V)
  open import SixHopfParity using (module L; I₁₁; id₁₁)
  open import EtaTop using (target)
  open import HopfLiftDesuspension using (suspend-composite-at)
  open import LowProducts using (unit-left)
  import StemSeven.EtaPre as Pre
  import SixRestriction as R
  import OddJames as O
  import SuspensionColumns as Columns
  import SixColumns
  import SixClassification
  import SixJames
  import SixFibre
  import TenthDescent
  import BinaryRead
  import FifthImage
  import SixHopfParity
  open IsGroupHom
  open S using (∣_∣₂)

  A = π'Gr 16 (S₊∙ 5)
  B = π'Gr 17 (S₊∙ 6)
  C = π'Gr 18 (S₊∙ 7)
  Y = Stem.G 7 2
  E₅ = suspMapπ'Hom {A = S₊∙ 5} 16
  E₆ = suspMapπ'Hom {A = S₊∙ 6} 17
  double = compGroupHom E₅ E₆

  private
    module Cy = Chart 239 Y (seventh-stem 2)
    span : (x : fst Y) → Σ[ n ∈ ℤ ] n ℤ[ Y ]· Cy.generator ≡ x
    span x = pos (fst (invEq (fst (seventh-stem 2)) x)) , Cy.generates x
    scale = Torsion.scale Y (π'-comm 16 {A = S₊∙ 11}) 120

    module On (h : SixJames.James) (p : SixJames.Agreement h) where
      module D = SixFibre.On h (fst p)
      module F = D.F
      module G = D.G
      module P = SixColumns.On h (SixClassification.On.pulls h p)
      module Range (U : AbGroup ℓ-zero) where
        module Col = Columns.For.On (S₊∙ 5) V
          (isConnectedSubtr 3 8 (isConnectedPath 11 (sphereConnected 11) _ _)) (fst h) U
        module I = Col.Initial 8 (isConnectedσ 4 {A = S₊∙ 5} (sphereConnected 5))
          (isConnectedSubtr 10 1 (isConnectedPath 11 (sphereConnected 11) _ _))
        module N = R.On U
        module Dom = R.Domain.On U

        off : (n : ℕ) → isContr (N.H (5 + n)) → isContr (N.H n)
          → isContr (Dom.H (5 + n)) → isEquiv (Col.column (5 + n))
        off n a b = Col.vanishing (5 + n) a (subst (λ Z → isContr S.∥ (V → Z) ∥₂)
          (sym (O.On.sphere U 5 n)) b)

        abstract
          through : Col.Below 18
          through = (((((((((I.through ,
            off 4 (N.away 0 8 0 refl) (N.away 0 3 5 refl) (Dom.away 1 3 0 refl)) , P.ten U) ,
            off 6 (N.away 1 0 8 refl) (N.away 0 5 3 refl) (Dom.away 2 0 3 refl)) ,
            off 7 (N.away 1 1 7 refl) (N.away 0 6 2 refl) (Dom.away 2 1 2 refl)) ,
            off 8 (N.away 1 2 6 refl) (N.away 0 7 1 refl) (Dom.away 2 2 1 refl)) ,
            off 9 (N.away 1 3 5 refl) (N.away 0 8 0 refl) (Dom.away 2 3 0 refl)) , P.fifteen U) ,
            off 11 (N.away 1 5 3 refl) (N.away 1 0 8 refl) (Dom.away 3 0 3 refl)) ,
            off 12 (N.away 1 6 2 refl) (N.away 1 1 7 refl) (Dom.away 3 1 2 refl)) ,
            off 13 (N.away 1 7 1 refl) (N.away 1 2 6 refl) (Dom.away 3 2 1 refl)

      abstract
        acyclic : All G.fib 16
        acyclic U = fibre (fst D.j) (isConnectedSubtr 3 3 D.first) U 16
          (isEquiv→isEmbedding (R.restriction (fst h) refl (fst D.j) (λ _ → refl)
            U 17 (Range.Col.embedding U 18 (Range.through U)))) (pt F.fib)

        high : isContr (π' 16 G.fib)
        high = detect 15 G.fib (isConnectedSubtr 3 6 D.second) acyclic

        small : isContr (π' 15 G.fib)
        small = detect 14 G.fib (isConnectedSubtr 3 6 D.second) (λ U → down U 15 (acyclic U))

      module Degree = L.Degree h D.j (λ _ → refl) 15 (SixFibre.Along.inclusion D.j 14 small high)
      module Edge = TenthDescent.Edge {X = S₊∙ 5} h D.j (λ _ → refl) 15
      module Test = BinaryRead.On Cy.generator span Degree.boundary
      H = L.H h 16
      δ = Degree.boundary

      abstract
        exact : (x : fst B) → isInKer H x → isInIm E₅ x
        exact x p = subst (isInIm E₅) (Iso.sec (fst (L.Source.adj 16)) x)
          (Edge.factor high (fst (L.Source.down 16) x)
            (sym (Iso.ret (fst (L.Target.adj 16)) _) ∙ cong (fst (L.Target.down 16)) p
              ∙ pres1 (snd (L.Target.down 16))))

        nz : ¬ isInKer δ Cy.generator
        nz = Test.detects λ z → T.rec Empty.isProp⊥ (λ { (v , t) →
          FifthImage.nonzero (sym t ∙ z v) }) (Degree.previous target FifthImage.killed)

        correct : (z : fst Y) → T.∥ Σ[ w ∈ fst B ]
          Σ[ r ∈ fst H w ≡ pos 2 ℤ[ Y ]· z ] isInKer E₆ w ∥₁
        correct z = T.rec T.squash₁ (λ { (d , hd) → subst (λ u → T.∥ Σ[ w ∈ fst B ]
              Σ[ e ∈ fst H w ≡ pos 2 ℤ[ Y ]· u ] isInKer E₆ w ∥₁)
            (secEq (fst (Stem.step 7 1)) z) (on-source d hd (invEq (fst (Stem.step 7 1)) z)) })
          (SixHopfParity.At.twice h p)
          where
          on-source : (d : π' 11 (S₊∙ 6)) → fst (L.H h 9) d ≡ pos 2 ℤ[ I₁₁ ]· id₁₁ →
            (a : fst (Stem.G 7 1)) → T.∥ Σ[ w ∈ fst B ]
              Σ[ r ∈ fst H w ≡ pos 2 ℤ[ Y ]· fst (fst (Stem.step 7 1)) a ] isInKer E₆ w ∥₁
          on-source d hd = S.elim (λ _ → isProp→isSet T.squash₁) λ β →
            let g = Pre.With.At.by β (S₊∙ 11) in
            T.∣ S.map (_∘∙ suspMap 16 β) d , (L.Right.natural 16 9 β h d
              ∙ cong (fst g) hd ∙ homPresℤ· g id₁₁ (pos 2)
              ∙ cong (pos 2 ℤ[ Y ]·_) (unit-left (suspMap 16 β))) , vanish β d ∣₁
            where
            vanish : (β : S₊∙ 17 →∙ S₊∙ 10) (d : π' 11 (S₊∙ 6)) →
              isInKer E₆ (S.map (_∘∙ suspMap 16 β) d)
            vanish β = S.elim (λ _ → S.isSetPathImplicit) λ u →
              cong ∣_∣₂ (suspend-composite-at 10 17 u (suspMap 16 β))
              ∙ cong (fst (Pre.With.At.by (suspMap 16 β) (S₊∙ 7)))
                  (isContr→isProp (fifth-stem 0) ∣ suspMap 10 u ∣₂ (1π' 12))
              ∙ pres1 (snd (Pre.With.At.by (suspMap 16 β) (S₊∙ 7)))

        binary : pos 2 ℤ[ FifthImage.A ]· fst δ Cy.generator ≡ 1π' 16
        binary = T.rec (S.squash₂ _ _) (λ { (w , eq , _) →
          sym (homPresℤ· δ Cy.generator (pos 2)) ∙ cong (fst δ) (sym eq)
            ∙ Degree.following w }) (correct Cy.generator)

        even : (x : fst B) → Σ[ z ∈ fst Y ] pos 2 ℤ[ Y ]· z ≡ fst H x
        even x = Cy.divide 119 2 refl (fst H x) (Test.transfer nz binary scale
          (sym (multiply Y Cy.generator 2 120) ∙ Cy.period _) _ (Degree.following x))

      module M = GroupStr (snd B)
      module N = GroupStr (snd Y)
      module K = GroupStr (snd C)

      abstract
        descend : (x : fst B) → isInIm double (fst E₆ x)
        descend x = T.rec T.squash₁ (λ { (w , eq , kill) →
          T.map (λ { (a , v) → a , cong (fst E₆) v ∙ pres· (snd E₆) x (M.inv w)
            ∙ cong (fst E₆ x K.·_) (presinv (snd E₆) w ∙ cong K.inv kill
              ∙ sym (K.·IdL _) ∙ K.·InvR _)
            ∙ K.·IdR _ })
            (exact (x M.· M.inv w) (pres· (snd H) x (M.inv w)
              ∙ cong (fst H x N.·_) (presinv (snd H) w ∙ cong N.inv (eq ∙ snd (even x)))
              ∙ N.·InvR _)) }) (correct (fst (even x)))

  abstract
    descend : (x : fst B) → isInIm double (fst E₆ x)
    descend x = T.rec T.squash₁ (λ { (h , p) → On.descend h p x }) SixJames.extension

module AtSeven where
  -- The nonzero class [ι₆,ι₆]ν² in π₁₇(S⁶) forces the next
  -- James boundary to be injective. Hence π₁₉(S⁷) desuspends to S⁶,
  -- and the even Hopf invariant there gives a second desuspension.
  open import Cubical.Foundations.Prelude
  import Cubical.Foundations.Isomorphism
  open import Cubical.Foundations.Equiv using (invEq)
  open import Cubical.Data.Int.Base using (ℤ; pos)
  import Cubical.Data.Empty as Empty
  open import Cubical.HITs.Sn using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; isInjective; isSurjective)
  open import Cubical.Algebra.Group.MorphismProperties using
    (isPropIsSurjective; compGroupEquiv; invGroupIso; GroupIso→GroupEquiv; idGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.Cyclic120 using (module Chart)
  open import SevenFibreHopf using (module Adj)
  open import SevenRestriction using (encode; u; letter; one)
  open import MarkedSixth using (sixth-stem)
  open import SixthCriterion using (wν²; killed)
  open import SixthNonzero using (nonzero)
  open AtSix using (A; B; C; E₅; E₆; double; descend)
  import SixthFibre
  import EleventhSixthKernel
  import JamesCupLift
  import TenthDescent
  import BinaryRead
  import LoopHopf
  open IsGroupHom

  private
    module Cup = JamesCupLift.At 4
    module L = LoopHopf.Between (S₊∙ 6) (S₊∙ 12)
    Y = π'Gr 17 (Ω (S₊∙ 13))
    e = compGroupEquiv (sixth-stem 5)
      (GroupIso→GroupEquiv (invGroupIso (Adj.adj (S₊∙ 12) 17)))
    module Cy = Chart 1 Y e
    span : (x : fst Y) → Σ[ n ∈ ℤ ] n ℤ[ Y ]· Cy.generator ≡ x
    span x = pos (fst (invEq (fst e) x)) , Cy.generates x

    module At (h : Cup.James) (p : Cup.Agreement encode u h) where
      open SixthFibre.On h p using (module D; module G; module F)
      module Low = L.With h D.j (λ _ → refl) 16
      module Edge = TenthDescent.Edge {X = S₊∙ 6} h D.j (λ _ → refl) 16
      H = π'Gr 16 F.fib
      δ = F.B→fib 16
      module Test = BinaryRead.On Cy.generator span δ

      abstract
        vanishing : isContr (π' 17 G.fib)
        vanishing = EleventhSixthKernel.On.fibre h p

        mono : isInjective Low.include
        mono x q = T.rec (S.squash₂ _ _) (λ { (v , t) → sym t
          ∙ cong (fst (G.fib→A 16)) (isContr→isProp vanishing v (1π' 17))
          ∙ pres1 (snd (G.fib→A 16)) }) (G.Ker-A→B⊂Im-fib→A 16 x q)

        witness : isInIm δ (fst Low.include wν²)
        witness = F.Ker-fib→A⊂Im-B→fib 16 _
          (Low.lower wν² ∙ cong (fst (L.Source.down 16)) killed
            ∙ pres1 (snd (L.Source.down 16)))

        injects : isInjective δ
        injects = Test.transfer
          (Test.detects λ z → T.rec Empty.isProp⊥ (λ { (v , t) →
            nonzero (mono wν² (sym t ∙ z v)) }) witness)
          (sym (homPresℤ· δ Cy.generator (pos 2)) ∙ cong (fst δ) (Cy.period _) ∙ pres1 (snd δ))
          (idGroupHom {G = Y}) (Cy.period _)

        onto : isSurjective E₆
        onto x = subst (isInIm E₆) (Cubical.Foundations.Isomorphism.Iso.sec
            (fst (L.Source.adj 17)) x)
          (Edge.factor vanishing (fst (L.Source.down 17) x)
            (injects _ (F.Im-A→B⊂Ker-B→fib 16 _ T.∣ fst (L.Source.down 17) x , refl ∣₁)))

  abstract
    onto-six : isSurjective E₆
    onto-six = T.rec (isPropIsSurjective E₆) (λ { (h , p) → At.onto h p })
      (Cup.extension encode one u letter)

    onto : isSurjective double
    onto x = T.rec T.squash₁ (λ { (v , q) → subst (isInIm double) q (descend v) }) (onto-six x)

module AtFive where
  -- For every element of 2-power order in π₁₇(S⁵), vanishing of the
  -- James invariant suffices for desuspension. The comparison fibre
  -- has no 2-torsion in degree fifteen, and the obstruction to lifting
  -- a specified order in the James fibre lies in π₁₈(S⁹), of exponent two.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Equiv using (isEquiv)
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
  open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
  open import Cubical.Functions.Embedding using (isEmbedding; isEquiv→isEmbedding)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Nat using (ℕ; suc; _^_; _+_)
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  import Cubical.HITs.SetTruncation as S
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Connected using (isConnectedSubtr; isConnectedPath)
  import Cubical.Homotopy.Loopspace
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; bot□)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; GroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import SevenFibreHopf using (module Adj)
  open import LoopDetection using (Mod)
  open import FibreCohomology using (fibre)
  open import FiveFibre using (James; Agreement)
  open import ThreeByThree using (send; Period)
  import NineKernel
  open import Cubical.Data.Sigma using (_×_)
  import EtaAdjointBoundary
  import FiveFibreCore
  open import Cubical.Homotopy.Group.LES using (module π'LES)
  import FiveRestriction as R
  import FiveColumns
  import JamesSixteen
  import LoopCancellation
  import BinaryExponent
  open IsGroupHom
  open import Cubical.Algebra.AbGroup.Base using (AbGroup)
  open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
  open import FiveRestriction using (U; V; module Extend)
  import FiveVanishNine as Nine
  import FiveVanish as Five
  import OddJames as O
  import SuspensionColumns as Columns

  module Through (h : U → V) (A : AbGroup ℓ-zero) where
    private
      module C = Columns.For.On (S₊∙ 4) V
        (isConnectedSubtr 3 6 (isConnectedPath 9 (sphereConnected 9) _ _)) h A
      module I = C.Initial 6 (isConnectedσ 3 {A = S₊∙ 4} (sphereConnected 4))
        (isConnectedSubtr 8 1 (isConnectedPath 9 (sphereConnected 9) _ _))
      module N = Nine.On A
      module O₄ = O.On A

      off : (n : ℕ) → isContr (N.H (4 + n)) → isContr (N.H n)
        → isContr S.∥ (U → EM A (4 + n)) ∥₂ → isEquiv (C.column (4 + n))
      off n p q = C.vanishing (4 + n) p (subst (λ Z → isContr S.∥ (V → Z) ∥₂)
        (sym (O₄.sphere 4 n)) q)

      abstract
        first : C.Below 7
        first = I.through , off 3 (N.away 0 6 0 refl) (N.away 0 2 4 refl) (O₄.five 3)

        next : isEquiv (C.column 8) → C.Below 11
        next eight = ((((first , eight) ,
          off 5 (N.away 1 0 6 refl) (N.away 0 4 2 refl) (O₄.five 4)) ,
          off 6 (N.away 1 1 5 refl) (N.away 0 5 1 refl) (Five.On.degree A 2)) ,
          off 7 (N.away 1 2 4 refl) (N.away 0 6 0 refl) (O₄.five 5))

        last : C.Below 11 → isEquiv (C.column 12) → C.Below 15
        last rest twelve = ((((rest , twelve) ,
          off 9 (N.away 1 4 2 refl) (N.away 1 0 6 refl) (O₄.five 6)) ,
          off 10 (N.away 1 5 1 refl) (N.away 1 1 5 refl) (Five.On.degree A 3)) ,
          off 11 (N.away 1 6 0 refl) (N.away 1 2 4 refl) (O₄.five 7))

    abstract
      embedding : isEquiv (C.column 8) → isEquiv (C.column 12) → isEquiv (C.column 16)
        → isEmbedding (Extend.compare A 18 h)
      embedding eight twelve sixteen = C.embedding 18 (((last (next eight) twelve , sixteen) ,
        off 13 (N.away 2 0 6 refl) (N.away 1 4 2 refl) (O₄.five 8)) ,
        off 14 (N.away 2 1 5 refl) (N.away 1 5 1 refl) (Five.On.degree A 4))


  source = π'Gr 16 (S₊∙ 5)
  E = suspMapπ'Hom {A = S₊∙ 4} 15
  private
    module A = Adj (S₊∙ 4) 15
    module B = Adj (S₊∙ 8) 15

  H : (h : James) → GroupHom source (π'Gr 16 (S₊∙ 9))
  H h = compGroupHom A.down (compGroupHom (π'∘∙Hom 15 h) B.up)

  module On (h : James) (p : Agreement h) where
    module M = FiveFibre.On h p
    module F = π'LES h
    module G = π'LES M.j
    module D = EtaAdjointBoundary.On {X = S₊∙ 9} h
    private
      open FiveFibre.On h p using (j; connected)
      X = π'Gr 15 F.fib
      W = π'Gr 14 G.fib
      d = G.B→fib 14

      abstract
        acyclic : Mod 2 G.fib 16
        acyclic Z two = fibre (fst j) (isConnectedSubtr 3 2 (FiveFibreCore.Outer.connected h)) Z 16
          (isEquiv→isEmbedding (R.restriction (fst h) refl (fst j) (λ _ → refl) Z 17
            (Through.embedding (fst h) Z (FiveColumns.On.eight h p Z two)
              (FiveColumns.On.twelve h p Z two) (JamesSixteen.On.sixteen h p Z two)))) (pt F.fib)

        triangle : (a : fst (π'Gr 15 (S₊∙ 4))) → fst E a ≡ fst A.up (fst (F.fib→A 15) (fst (G.A→B 15) a))
        triangle = S.elim (λ _ → S.isSetPathImplicit) λ u →
            cong S.∣_∣₂ (bot□ {A = S₊∙ 4} 15 u)
            ∙ cong (fst A.up) (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

        kernel : (v : fst X) → isInKer (F.fib→A 15) v → Period 2 X v
        kernel v q = T.rec (S.squash₂ _ _) (λ { (z , r) →
          cong (pos 2 ℤ[ X ]·_) (sym r) ∙ send {n = 2} (D.δ 15) z (NineKernel.two z) }) (D.exact 15 v q)

      module C = LoopCancellation.For G.fib (isConnectedSubtr 4 3 connected) 13 acyclic
      import NineJamesDetection as Detection
      module V = Detection.For G.fib (isConnectedSubtr 4 3 connected)
      U₄ = π'Gr 15 (S₊∙ 4)
      g = G.fib→A 15
      i = G.A→B 15

      -- Lift a half in the comparison fibre to a half in the
      -- kernel. This lets us keep the period when lifting through j.
      abstract
        divide : (x : fst U₄) → isInKer i x →
          T.∥ Σ[ y ∈ fst U₄ ] isInKer i y × (pos 2 ℤ[ U₄ ]· y ≡ x) ∥₁
        divide x r = T.rec T.squash₁ (λ { (v , t) → T.map
          (λ { (u , w) → fst g u , G.Im-fib→A⊂Ker-A→B 15 _ T.∣ u , refl ∣₁ ,
            sym (homPresℤ· g u (pos 2)) ∙ cong (fst g) w ∙ t })
            (V.halves 13 acyclic v) }) (G.Ker-A→B⊂Im-fib→A 15 x r)

      module LiftPeriod = BinaryExponent.Comparison (π'-comm 14 {A = S₊∙ 4}) i d
        (G.Ker-B→fib⊂Im-A→B 14) divide C.cancel

      abstract
        factor : (k : ℕ) (v : fst X) → Period (2 ^ k) (π'Gr 15 (Cubical.Homotopy.Loopspace.Ω (S₊∙ 5))) (fst (F.fib→A 15) v) →
          T.∥ Σ[ a ∈ fst U₄ ] Period (2 ^ suc k) U₄ a × (fst i a ≡ v) ∥₁
        factor k v q = LiftPeriod.lift (suc k) v (multiply X v 2 (2 ^ k) ∙ kernel _
          (homPresℤ· (F.fib→A 15) v (pos (2 ^ k)) ∙ q))

    abstract
      primary : (k : ℕ) (x : fst source) → Period (2 ^ k) source x → isInKer (H h) x →
        T.∥ Σ[ a ∈ fst (π'Gr 15 (S₊∙ 4)) ] Period (2 ^ suc k) (π'Gr 15 (S₊∙ 4)) a × (fst E a ≡ x) ∥₁
      primary k x r q = T.rec T.squash₁ (λ { (v , t) → T.map
        (λ { (a , z , s) → a , z , triangle a ∙ cong (fst A.up) (cong (fst (F.fib→A 15)) s ∙ t)
          ∙ Iso.sec (fst A.adj) x })
        (factor k v (cong (pos (2 ^ k) ℤ[ π'Gr 15 (Cubical.Homotopy.Loopspace.Ω (S₊∙ 5)) ]·_) t ∙ send {n = 2 ^ k} A.down x r)) })
        (F.Ker-A→B⊂Im-fib→A 15 (fst A.down x)
          (isoFunInjective (fst B.adj) _ _ (q ∙ sym (pres1 (snd B.up)))))
