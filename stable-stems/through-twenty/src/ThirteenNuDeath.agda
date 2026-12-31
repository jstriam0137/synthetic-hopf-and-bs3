{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenNuDeath where

-- The exceptional vanishing [ι₁₃,ν₁₃] = 0. Realize the chosen
-- coextension one sphere lower. Its Hopf projection detects W₁₃,
-- and its composite with ν is a suspended Toda value up to sign.

open import Cubical.Foundations.Prelude
import Cubical.HITs.SetTruncation as ST

private module ThirteenSigmaInterchange where
  -- On S¹³ one cannot use stable commutativity in total degree 15.
  -- The octonionic projection starts on S⁹, so the join square still
  -- applies to classes of stem eight that come from S³.
  open import Cubical.Foundations.Pointed using (_→∙_; _∘∙_)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import StableStems.SeventhRange using () renaming (projection to σ)
  open import SuspensionComposition using (iterate; module Along)
  open import JoinInterchange using (normalize-many)
  open import ReadSuspensions using (on-map)
  import GradedInterchange as Sign
  import StemSeven.EtaPre as Pre
  open ST using (∣_∣₂)

  pre = Pre.With.At.by (σ 11) (S₊∙ 13)
  post = π'∘∙Hom 27 (σ 4)
  left = compGroupHom (iterate 17 9 10) post
  right = compGroupHom (iterate 17 9 3) pre

  abstract
    low : (x : π' 11 (S₊∙ 3)) →
      fst left (fst (iterate 10 2 7) x) ≡ fst right (fst (iterate 10 2 7) x)
    low = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      cong (fst post) (on-map 10 2 17 g) ∙ sym (Top.positive g 175 refl)
        ∙ cong (fst pre) (sym (on-map 10 2 10 g))
      where
      module Top (g : S₊∙ 11 →∙ S₊∙ 3) = Sign.Square.Raised 15 8 10 2 (σ 0) g refl refl refl refl
        (fst (Along.ordinary 15 8 11 (σ 0))) (fst (Along.ordinary 15 8 3 (σ 0))) refl refl
        (normalize-many 15 8 12 (σ 0)) (normalize-many 15 8 4 (σ 0))

private module ThirteenJamesLift where
  -- A map into the second James stage on S¹¹ which projects to
  -- η₂₂ realizes a desuspension of the Whitehead square on S¹³.
  open import Cubical.Foundations.Pointed
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Sum.Base as Sum
  import Cubical.Data.Empty as Empty
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.HITs.Susp using (merid)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom; 1π')
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
  open import StableStems.ClassicalLow using (first; first-at-one)
  open import WhiteheadReadout using (module TwoCases)
  import TwelfthUpper
  open TwelfthUpper.Diagram
  open TwelfthUpper.Obstructions using (W₁₃; W₁₂η)
  open import LowProducts using (η)
  import TwelfthUpperCharts
  import TwelfthStable
  import JamesExact
  open IsGroupHom
  open ST using (∣_∣₂)

  module Stage = JamesExact.On 9
  module R = Stage.Degree 22
  read = π'∘∙Hom 22 Stage.project

  private
    module A = TwoCases (first 19)
    module B = TwoCases (first 20)
    module L = TwelfthUpperCharts.At TwelfthStable.nonzero
    module C = TwoCases L.thirteen
    a = Twelve.Current.attaching
    i = π'∘∙Hom 22 Stage.bottom
    abstract
      kill : (x : fst A₁₁) → isInKer read (fst i x)
      kill = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        cong ∣_∣₂ (constantPointed≡ (Stage.project ∘∙ (Stage.bottom ∘∙ u))
          (funExt λ _ → sym (merid (pt (S₊∙ 21)))))

      kernel : (x : fst A₁₂) → isInKer E₁₂ x → isInIm E₁₁ x
      kernel x p = T.rec T.squash₁ (λ { (v , t) → Sum.rec
        (λ z → T.∣ 1π' 23 , pres1 (snd E₁₁) ∙ sym (pres1 (snd a)) ∙ cong (fst a) (sym z) ∙ t ∣₁)
        (λ z → T.∣ L.generator , L.suspension ∙ cong (fst a) (sym z) ∙ t ∣₁) (B.cases v) })
        (Twelve.Current.preimage (10 , refl) (9 , refl) x p)

  abstract
    square : (u : π' 23 Stage.cf) → fst read u ≡ ∣ η 19 ∣₂ →
      fst E₁₂ (fst R.realize u) ≡ W₁₃
    square u p = Sum.rec (λ z → Empty.rec (live z)) (λ q → q ∙ L.thirteen-one)
      (C.cases (fst E₁₂ (fst R.realize u)))
      where
      live : ¬ isInKer E₁₂ (fst R.realize u)
      live z = T.rec Empty.isProp⊥ (λ { (x , q) → A.live (first-at-one 19 ∙ sym p
        ∙ cong (fst read) (sym (R.mono (8 , refl) (R.realize-bottom x ∙ q))) ∙ kill x) })
        (kernel (fst R.realize u) z)

private module ThirteenSmallBracket where
  -- The tenth-stem identity W₁₁ = 3σ₁₁ν₁₈ gives a particular value
  -- of ⟨W₁₁,η₂₁,ν₂₂⟩. Two suspensions of this value vanish by the
  -- low-dimensional product calculation, with no indeterminacy test.

  private module ThirteenSigmaBar where
    -- The shuffle on the right lands in π₂₈(S¹⁶), already stable and
    -- zero. On the left it would have landed in π₂₅(S¹³), where W₁₃
    -- survives. The preceding interchange is what makes the move valid.

    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import SuspensionComposition using (iterate; module Post)
    open ThirteenSigmaInterchange

    private module ThirteenSigmaCentral where
      -- ε comes from S³, whereas ση commutes by interchanging just the
      -- last two factors. Cancel the latter term from ε = ν̄ + ση.
      open import Cubical.Foundations.Pointed using (_∘∙_; ∘∙-assoc)
      open import Cubical.HITs.Sn.Base using (S₊∙)
      open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
      open import StableStems.SeventhRange using () renaming (projection to σ)
      open import NineProducts using (epsilon)
      open import NuBar using (ν̄)
      open import MarkedProducts using (ση)
      open import HopfProducts using (η₁₇)
      open import ConeMarked using (η₁₀)
      import LowClassification as Low
      import EtaSigma
      open ST using (∣_∣₂)
      open IsGroupHom

      private
        module A = GroupStr (snd (π'Gr 27 (S₊∙ 13)))
        module Cancel = GroupTheory (π'Gr 27 (S₊∙ 13))

        abstract
          mixed : fst left ση ≡ fst right ση
          mixed = cong (fst post) (cong (fst (iterate 17 9 10)) (sym EtaSigma.commute)
              ∙ Post.natural 17 10 9 η₁₀ 10 ∣ σ 2 ∣₂)
            ∙ cong ∣_∣₂ (sym (∘∙-assoc (σ 4) _ (σ 12)))
            ∙ cong (fst pre) (sym (Post.natural 17 16 9 (σ 1) 3 ∣ η₁₇ ∣₂))

      abstract
        commute : fst left ν̄ ≡ fst right ν̄
        commute = Cancel.·CancelR (fst right ση)
          (cong (fst left ν̄ A.·_) (sym mixed)
            ∙ sym (pres· (snd left) ν̄ ση) ∙ cong (fst left) (sym epsilon)
            ∙ low Low.generator ∙ cong (fst right) epsilon ∙ pres· (snd right) ν̄ ση)

    open import Cubical.Foundations.Pointed using (_∘∙_)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
    open import Cubical.Homotopy.Connected using (isConnectedSubtr)
    open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
    open import StableStems.SeventhRange using () renaming (projection to σ)
    open import LowProducts using (ν; η)
    open ThirteenSigmaCentral
    import NineSpectrumShuffle
    import NuBar as N
    import NullHopf
    import MarkedNullHopf
    import TwelfthStable
    import TodaIndeterminacy
    import StableTodaLift
    open ST using (∣_∣₂)
    open IsGroupHom

    private
      module A = GroupStr (snd (π'Gr 20 (S₊∙ 13)))
      module B = GroupStr (snd (π'Gr 27 (S₊∙ 13)))
      module C = GroupTheory (π'Gr 27 (S₊∙ 13))
      module T = NineSpectrumShuffle.At (ν 8) (η 13) (ν 12) (σ 11)
      module B₁₀ = TodaIndeterminacy.Spheres N.ν₁₀ N.η₁₃ N.ν₁₄
      module B₁₃ = TodaIndeterminacy.Spheres (ν 8) (η 13) (ν 12)
      module R = StableTodaLift.Raise N.ν₁₀ N.η₁₃ N.ν₁₄

      x = fst (iterate 17 9 3) N.ν̄
      f = π'∘∙Hom 27 (ν 8)

      abstract
        null : ∣ ν 12 ∘∙ σ 11 ∣₂ ≡ 1π' 27
        null = sym (Post.natural 21 14 11 (ν 7) 5 ∣ σ 6 ∣₂)
          ∙ cong (fst (iterate 21 11 5)) (NullHopf.other-order MarkedNullHopf.full)
          ∙ pres1 (snd (iterate 21 11 5))

        member : T.L.InBracket (A.inv x)
        member = transport (sym (B₁₃.agree (A.inv x)))
          (R.odd 1 N.ν̄ (transport (B₁₀.agree N.ν̄) N.member))

        shuffle : fst pre (A.inv x) ≡ 1π' 28
        shuffle = T.on-classes (isConnectedSubtr 3 11 (sphereConnected 13)) _ (1π' 28)
          member (Iso.fun ST.PathIdTrunc₀Iso null)
          (λ _ _ → isContr→isProp (TwelfthStable.stable 2) _ _)
          ∙ cong B.inv (pres1 (snd f)) ∙ C.inv1g

    abstract
      zero : fst left N.ν̄ ≡ 1π' 28
      zero = commute ∙ sym (C.invInv _) ∙ cong B.inv (sym (presinv (snd pre) x) ∙ shuffle) ∙ C.inv1g

  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.GroupoidLaws using (rUnit)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Sigma using (ΣPathP)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StableStems.SeventhRange using () renaming (projection to σ)
  open import SuspensionComposition using (iterate; module Post)
  open import HigherStems.ScalarComposition using (degree; source-degree)
  open import HigherStems.TodaNullVariation using (module SameLeftClass)
  open import LowProducts using (ν; η)
  import HigherStems.TodaNaturality as Natural
  import StemSeven.EtaPre as Pre

  import NineKernel
  import NuBar as N
  import NullHopf
  import TenthDetection
  import TodaIndeterminacy
  import StableTodaLift
  import JamesExact
  open ST using (∣_∣₂)

  module Stage = JamesExact.On 9
  module Br = TodaIndeterminacy.Spheres Stage.attach (η 18) (ν 17)

  private
    module A = NineKernel.James.Degree 9 19
    module R = StableTodaLift.Raise N.ν₁₀ N.η₁₃ N.ν₁₄
    module B = TodaIndeterminacy.Spheres N.ν₁₀ N.η₁₃ N.ν₁₄

    p = σ 2 ∘∙ degree 17 3
    pre = Pre.With.At.by (ν 12) (S₊∙ 11)
    post = π'∘∙Hom 25 p
    module Shift = Natural.Post p (ν 13) (η 18) (ν 17)
    module Change = SameLeftClass (p ∘∙ ν 13) Stage.attach (η 18) (ν 17)
    module M = Stage.M
    forget : M.Q.fib →∙ S₊∙ 11
    forget = fst , refl

    abstract
      mark : ∣ p ∘∙ ν 13 ∣₂ ≡ ∣ Stage.attach ∣₂
      mark = cong (fst pre) (source-degree 17 3 (σ 2))
        ∙ homPresℤ· pre ∣ σ 2 ∣₂ (pos 3)
        ∙ cong (pos 3 ℤ[ π'Gr 20 (S₊∙ 11) ]·_) (sym NullHopf.at-eleven)
        ∙ TenthDetection.Whitehead.eleven ∙ cong ∣_∣₂ (sym (∘∙-idˡ (NineKernel.James.W.w 9)))
        ∙ sym (A.agrees ∣ idfun∙ (S₊∙ 21) ∣₂)
        ∙ cong ∣_∣₂ (sym (∘∙-assoc forget M.rim (idfun∙ _))
          ∙ cong (_∘∙ idfun∙ _) (ΣPathP (refl , sym (rUnit refl))) ∙ ∘∙-idˡ Stage.attach)

      multiple : (x : π' 25 (S₊∙ 17)) →
        fst post (fst (iterate 24 16 1) x)
          ≡ pos 3 ℤ[ π'Gr 25 (S₊∙ 11) ]· fst (π'∘∙Hom 25 (σ 2)) (fst (iterate 24 16 1) x)
      multiple = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        let f = Pre.With.At.by u (S₊∙ 11)
        in cong (fst f) (source-degree 17 3 (σ 2)) ∙ homPresℤ· f ∣ σ 2 ∣₂ (pos 3)

  value : π' 26 (S₊∙ 11)
  value = fst post (fst (iterate 17 9 8) N.ν̄)

  abstract
    member : Br.Triple.InBracket value
    member = transport (sym (Br.agree value))
      (Change.member mark _ (Shift.member _ (R.even 4 N.ν̄ (transport (B.agree N.ν̄) N.member))))

    zero : fst (iterate 25 10 2) value ≡ 1π' 28
    zero = cong (fst (iterate 25 10 2)) (multiple (fst (iterate 17 9 7) N.ν̄))
      ∙ homPresℤ· (iterate 25 10 2) _ (pos 3)
      ∙ cong (pos 3 ℤ[ π'Gr 27 (S₊∙ 13) ]·_) (Post.natural 25 17 10 (σ 2) 2
        (fst (iterate 17 9 8) N.ν̄) ∙ ThirteenSigmaBar.zero)
      ∙ rUnitℤ· _ (pos 3)

open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Third using (third-stem; third-stem-at-one)
open import StableStems.Range using (module Stem)
open import StemSeven.Cyclic120 using (module Chart)
open import HopfLiftDesuspension using (suspend-composite-at)
open import SuspensionComposition using (iterate)
open import LowProducts using (ν; η)
open import FifteenUpperKernel using (module Thirteen; E₁₃; B₁₃; B₁₄)
open ThirteenSmallBracket using (module Br; module Stage; value; member; zero)
open ThirteenJamesLift using (module R; square)
import FourteenTopAxes
import FifteenUpperKernel
import CofiberBracketShuffle
open IsGroupHom
open ST using (∣_∣₂)

private
  module F = CofiberBracketShuffle.At Stage.attach (η 18) (ν 17)
  module H = GroupTheory B₁₃
  module G = GroupStr (snd B₁₃)
  module D = Stage.Degree 25
  E = iterate 26 11 1
  read = compGroupHom D.realize E
  inc = π'∘∙Hom 25 Stage.bottom
  d = Thirteen.Current.attaching

  abstract
    connected : isConnected 3 (typ Stage.cf)
    connected = isConnectedCofib 1 (isConnectedFunCancel' (fst Stage.attach) (λ _ → tt) 2
      (isConnected→isConnectedFun 3 (isConnectedSubtr 3 9 (sphereConnected 11)))
      (isConnected→isConnectedFun 2 (isConnectedSubtr 2 20 (sphereConnected 21))))

    natural : (x : π' 24 (S₊∙ 12)) →
      fst E (ST.map (_∘∙ ν 19) x) ≡ ST.map (_∘∙ ν 20) (fst (iterate 23 11 1) x)
    natural = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong ∣_∣₂ (suspend-composite-at 23 26 u (ν 19))

    compare : (p : Br.Triple.Left) (q : Br.Triple.Right) →
      Br.Triple.value p q ≡ value → isInKer d ∣ ν 20 ∣₂
    compare p q t = cong (ST.map (_∘∙ ν 20))
        (sym (square ∣ u ∣₂ (cong ∣_∣₂ (F.lift p))))
      ∙ sym (natural (fst R.realize ∣ u ∣₂))
      ∙ cong (fst E) (sym (Stage.natural 25 22 u (ν 18)))
      ∙ cong (fst read) (F.shuffle connected p q)
      ∙ presinv (snd read) (fst inc (Br.Triple.value p q))
      ∙ cong G.inv (cong (fst read) (cong (fst inc) t)
        ∙ cong (fst E) (D.realize-bottom value) ∙ zero)
      ∙ H.inv1g
      where
      u : S₊∙ 23 →∙ Stage.cf
      u = F.coextension p

  module C = Chart 23 (Stem.G 3 20) (third-stem 20)

abstract
  vanishes : isInKer d ∣ ν 20 ∣₂
  vanishes = T.rec (ST.squash₂ _ _) (λ { (p , q , t) → compare p q t }) member

  column : (x : fst (Stem.G 3 20)) → isInKer d x
  column x = let k = pos (fst (invEq (fst (third-stem 20)) x)) in
    cong (fst d) (sym (C.generates x)) ∙ homPresℤ· d C.generator k
      ∙ cong (k ℤ[ B₁₃ ]·_) (cong (fst d) (third-stem-at-one 20) ∙ vanishes)
      ∙ rUnitℤ· B₁₃ k

  injective : isInjective E₁₃
  injective x p = T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t ∙ column v })
    (Thirteen.Current.preimage (9 , refl) (8 , refl) x p)

step : FourteenTopAxes.Live → GroupEquiv B₁₃ B₁₄
step live = BijectionIsoToGroupEquiv (bijIso E₁₃ injective (FifteenUpperKernel.At.thirteen live))
