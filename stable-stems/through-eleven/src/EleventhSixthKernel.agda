{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EleventhSixthKernel where

private
  module EleventhReadout where
    -- A degree-seventeen class is detected by maps to EM spaces after
    -- killing π₁₆. The correction from π₁₇(S¹⁶) has exponent two
    -- and is also annihilated by three since precomposition with
    -- a suspension is additive.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
    open import Cubical.Foundations.HLevels
    open import Cubical.Foundations.Univalence using (ua)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
    open import Cubical.HITs.Susp using (Susp; Susp∙; suspFun∙; north; south; merid)
    import Cubical.HITs.Pushout as P
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.SetTruncation as S
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
    open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; isInKer)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import Cubical.Algebra.AbGroup.Base using (AbGroup)
    open import SyntheticGeometry.Cellular.EMRecognition using (connected-truncated-model)
    open import StableStems.ClassicalLow using (first)
    import StableStems.Range as Range
    import StemSeven.EtaPre as Pre
    open import StemSeven.TorsionTransfer using (inverse)
    open import StemSeven.Cyclic120 using (module Chart)
    open import SuspendedClasses using (normalize; step)
    open import HopfKernel.AttachmentKernel using (post-surjective; post-injective)
    open import CellObstruction using (Null; pointed)
    open import EleventhTransgression using (cap)
    open import TripleCriterion using (higher)
    import FibreConeExcision
    open IsGroupHom using (pres1)

    module On (G : Pointed₀) where
      Vanishes : Type₀ → Type₀
      Vanishes Z = (a b : Z) (r : typ G → a ≡ b) (v : S₊ 17 → typ G) → Null (cap (r ∘ v))

      module Detect (vanish : (A : AbGroup ℓ-zero) → Vanishes (EM A 18))
        (Y : Pointed₀) (c : isConnected 18 (typ Y)) (f : G →∙ Y) where
        private
          U = Susp∙ (typ Y)
          Z : Pointed₀
          Z = Tr.hLevelTrunc 20 (typ U) , Tr.∣ north ∣ₕ
          t : U →∙ Z
          t = Tr.∣_∣ₕ , refl
          ct : isConnectedFun 20 (fst t)
          ct = elim.isConnectedPrecompose (fst t) 20 (λ P → Tr.elim (λ x → snd (P x)) , λ _ → refl)
          cZ : isConnected 19 (typ Z)
          cZ = isConnectedFun→isConnected 19 (isConnectedFunCancel (fst t) (λ _ → tt) 18
            (isConnectedFunSubtr 18 2 (fst t) ct) (isConnected→isConnectedFun 19 (isConnectedSusp 18 c)))
          model = connected-truncated-model 16 Z cZ (Tr.isOfHLevelTrunc 20)
          zero : Vanishes (typ Z)
          zero = subst Vanishes (ua (fst (snd model))) (vanish (fst model))
          e = step Y 16 16 c (15 , refl)

          abstract
            suspended : (v : S₊∙ 17 →∙ G) →
              S.∣ suspFun∙ (fst (f ∘∙ v)) ∣₂ ≡ 1π' 18
            suspended v = post-injective 17 t ct _ (pointed (t ∘∙ suspFun∙ (fst (f ∘∙ v)))
              (subst Null (funExt λ { north → refl ; south → refl ; (merid x i) → refl })
                (zero (fst t north) (fst t south) (λ x → cong (fst t) (merid (fst f x))) (fst v))))

        abstract
          kernel : (x : π' 17 G) → isInKer (π'∘∙Hom 16 f) x
          kernel = S.elim (λ _ → S.isSetPathImplicit) λ v → sym (retEq (fst e) _)
            ∙ cong (invEq (fst e)) (cong S.∣_∣₂ (sym (normalize 16 (f ∘∙ v)))
              ∙ suspended v ∙ sym (pres1 (snd e))) ∙ retEq (fst e) _

      H = π'Gr 15 G
      K = π'Gr 16 G

      private
        module Attach (cg : isConnected 17 (typ G))
          (vanish : (A : AbGroup ℓ-zero) → Vanishes (EM A 18))
          (e : GroupEquiv (ℤGroup/ 3) H) (w : S₊∙ 16 →∙ G)
          (g : S.∣ w ∣₂ ≡ Chart.generator 2 H e) where
          cw : isConnectedFun 16 (fst w)
          cw = isConnectedFunCancel' (fst w) (λ _ → tt) 16
            (isConnected→isConnectedFun 17 cg)
            (isConnected→isConnectedFun 16 (isConnectedSubtr 16 1 (sphereConnected 16)))
          module C = FibreConeExcision.Attachment 16 16 2 refl (sphereConnected 16)
            w (isConnectedFunSubtr 3 13 (fst w) cw)
          open C using (Y; j)
          L = π'Gr 15 Y
          i = π'∘∙Hom 15 j
          module Eta = Range.Stem 1
          η = fst (Eta.step 12)
          post = π'∘∙Hom 16 w
          abstract
            base : isInKer i (Chart.generator 2 H e)
            base = cong (fst i) (sym g)
              ∙ pointed (j ∘∙ w) T.∣ pt Y , funExt (λ x → sym (P.push x)) ∣₁

            collapse : (x : fst H) → isInKer i x
            collapse x = let d = pos (fst (invEq (fst e) x)) in
              cong (fst i) (sym (Chart.generates 2 H e x))
              ∙ homPresℤ· i _ d ∙ cong (d ℤ[ L ]·_) base ∙ rUnitℤ· L d

            connected : isConnected 18 (typ Y)
            connected = higher Y 15 (isConnectedCofib 15 cw) (1π' 16 , λ y →
              T.rec (S.squash₂ _ _) (λ { (x , q) → sym (collapse x) ∙ q })
                (post-surjective 15 j (inrConnected 17 (λ _ → tt) (fst w)
                  (isConnected→isConnectedFun 17 (sphereConnected 16))) y))

            three : (v : fst (Eta.G 12)) → pos 3 ℤ[ K ]· fst post (fst η v) ≡ 1π' 17
            three = S.elim (λ _ → S.isSetPathImplicit) λ β →
              sym (homPresℤ· (Pre.With.At.by β G) S.∣ w ∣₂ (pos 3))
              ∙ cong (fst (Pre.With.At.by β G)) (Chart.period 2 H e S.∣ w ∣₂)
              ∙ pres1 (snd (Pre.With.At.by β G))

            correction : (v : fst (Eta.G 13)) → isInKer post v
            correction v = sym (snd (inverse 2 3 1 1 refl) K (fst post v)
              (sym (homPresℤ· post v (pos 2)) ∙ cong (fst post) (Chart.period 1 _ (first 13) v)
                ∙ pres1 (snd post)))
              ∙ cong (pos 1 ℤ[ K ]·_) (cong (pos 3 ℤ[ K ]·_) (cong (fst post) (sym (secEq η v)))
                ∙ three (invEq η v)) ∙ rUnitℤ· K (pos 1)

            trivial : (x : fst K) → x ≡ 1π' 17
            trivial x = T.rec (S.squash₂ _ _) (λ { (v , q) → sym q ∙ correction v })
              (C.kernel x (Detect.kernel vanish Y connected j x))

        representative : (x : fst H) → T.∥ Σ[ w ∈ (S₊∙ 16 →∙ G) ] S.∣ w ∣₂ ≡ x ∥₁
        representative = S.elim (λ _ → isProp→isSet T.squash₁) λ w → T.∣ w , refl ∣₁

      abstract
        trivial : isConnected 17 (typ G) → T.∥ GroupEquiv (ℤGroup/ 3) H ∥₁ →
          ((A : AbGroup ℓ-zero) → Vanishes (EM A 18)) →
          (x : fst K) → x ≡ 1π' 17
        trivial cg chart vanish x = T.rec (S.squash₂ _ _) (λ e →
          T.rec (S.squash₂ _ _) (λ { (w , g) → Attach.trivial cg vanish e w g x })
            (representative (Chart.generator 2 H e))) chart

-- The two successive obstructions to injectivity of E₆ arise from
-- π₁₉(S¹³) and π₁₇ of the second James fibre. The latter vanishes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; hLevelEM)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; bot□)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupIso; GroupIso→GroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import SevenFibreHopf using (module Adj; module Source)
open import SevenRestriction using (encode; u; letter; one)
open import MarkedSixth using (sixth-stem)
open import SuspensionComposition using (iterate)
import JamesCupLift
import SixthFibre
import EleventhTransgression
import EleventhCubic
import EleventhFifthKernel as Fifth
open IsGroupHom using (pres1)

A = π'Gr 16 (S₊∙ 6)
E₆ = suspMapπ'Hom {A = S₊∙ 6} 16

private
  module Cup = JamesCupLift.At 4
  module Target = Chart 1 (π'Gr 17 (Ω (S₊∙ 13))) (compGroupEquiv (sixth-stem 5)
    (GroupIso→GroupEquiv (invGroupIso (Adj.adj (S₊∙ 12) 17))))

module On (h : Cup.James) (p : Cup.Agreement encode u h) where
  open SixthFibre.On h p using (module D; module G; module F; pulls; connected; chart)
  private
    c = pt F.fib
    j = fst D.j
    cj : isConnectedFun 17 j
    cj y = Tr.rec isPropIsContr (λ q → subst (λ z → isConnected 17 (fiber j z)) q connected)
      (fst (isConnectedPath 1 (isConnectedSubtr 2 5 D.first) c y))
    module R = EleventhReadout.On G.fib
    module C = EleventhCubic.On (fst h) pulls j cj c
    module L = EleventhTransgression.On j c

    abstract
      vanishes : (B : AbGroup ℓ-zero) → R.Vanishes (EM B 18)
      vanishes B a z r = M.vanishing (C.every B M.class)
        where
        module M = L.Test cj (isConnectedSubtr 4 3 D.first) (hLevelEM B 18) a z r

    adj = fst (Source.adj 16)
    project = F.fib→A 16
    include = G.A→B 16
    H = π'Gr 16 F.fib
    d = F.B→fib 16

    abstract
      square : (x : fst A) → fst E₆ x ≡ Iso.fun adj (fst project (fst include x))
      square = S.elim (λ _ → S.isSetPathImplicit) λ f →
        cong S.∣_∣₂ (bot□ {A = S₊∙ 6} 16 f)
        ∙ cong (Iso.fun adj) (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

      boundary : (x : fst A) → isInKer E₆ x → isInKer include (pos 2 ℤ[ A ]· x)
      boundary x q = homPresℤ· include x (pos 2)
        ∙ T.rec (S.squash₂ _ _) (λ { (v , t) → cong (pos 2 ℤ[ H ]·_) (sym t)
          ∙ sym (homPresℤ· d v (pos 2)) ∙ cong (fst d) (Target.period v) ∙ pres1 (snd d) })
          (F.Ker-fib→A⊂Im-B→fib 16 (fst include x)
            (sym (Iso.ret adj _) ∙ cong (Iso.inv adj) (sym (square x) ∙ q) ∙ pres1 (snd (Source.down 16))))

  abstract
    fibre : isContr (fst R.K)
    fibre = 1π' 17 , λ x → sym (R.trivial connected chart vanishes x)

    sharp : (x : fst A) → isInKer E₆ x → pos 2 ℤ[ A ]· x ≡ 1π' 17
    sharp x q = T.rec (S.squash₂ _ _) (λ { (v , w) → sym w
      ∙ cong (fst (G.fib→A 16)) (sym (snd fibre v)) ∙ pres1 (snd (G.fib→A 16)) })
      (G.Ker-A→B⊂Im-fib→A 16 _ (boundary x q))

abstract
  sharp : (x : fst A) → isInKer E₆ x → pos 2 ℤ[ A ]· x ≡ 1π' 17
  sharp x q = T.rec (S.squash₂ _ _) (λ { (h , p) → On.sharp h p x q })
    (Cup.extension encode one u letter)

  sharp-twice : (x : fst Fifth.A) → isInKer (iterate 15 4 2) x → pos 4 ℤ[ Fifth.A ]· x ≡ 1π' 16
  sharp-twice x q = multiply Fifth.A x 2 2 ∙ Fifth.killed _
    (homPresℤ· Fifth.E₅ x (pos 2) ∙ sharp (fst Fifth.E₅ x) q)
