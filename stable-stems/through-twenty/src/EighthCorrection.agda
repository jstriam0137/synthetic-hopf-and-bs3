{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighthCorrection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.AbGroup.Base using (AbGroup)

private module EighthCubic where
  import LoopFibreExtension
  open import Cubical.HITs.Sn using (sphereConnected)
  open import Cubical.Homotopy.Freudenthal using (isConnectedσ)

  -- The integral cubic class on ΩS⁹ generates degree twenty-four with
  -- arbitrary coefficients. Its triple restricts to zero on the
  -- James fibre. On relative spheres we can cancel three over ℤ.
  open import Cubical.Foundations.Equiv using (_≃_; fiber; invEq; secEq)
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Int.Properties using (·Comm; ·suc→0)
  open import Cubical.HITs.Sn using (S₊; S₊∙)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
  open import Cubical.ZCohomology.Base using (coHomK; coHomK-ptd)
  open import Cubical.ZCohomology.GroupStructure using (0ₖ; _+ₖ_; coHomGr; rUnitₖ)
  open import Cubical.ZCohomology.Groups.Sn using (Hⁿ-Sⁿ≅ℤ)
  open import Cubical.ZCohomology.Properties using (isConnectedKn)
  open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_; _⌣ₖ_)
  open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
  open import SyntheticGeometry.Cellular.HomotopyDimension using (inhabited)
  open import CellObstruction using (Null)
  open import EightLetterRestriction using (U; V; encode; u)
  open import CohomologyCoordinates using (Coordinates; realize; transport-coordinates; module With)
  open import DividedCoordinates using (cup)
  import JamesWordClasses
  open JamesWordClasses.At 6 using (linear; quadratic; cubic)
  import EightLetterProduct as Product
  import EightLetterTest as Test
  import WordClasses
  import CoefficientShift as Shift
  import EighthTransgression

  private
    K = coHomK 24
    triple : K → K
    triple x = x +ₖ (x +ₖ x)
    t : U → K
    t = cubic ∘ fst encode

    module Basis (A : AbGroup ℓ-zero) where
      eight : Coordinates 8 linear (EM∙ A 8)
      eight = WordClasses.First.linear A 7 Test.connected linear (λ _ _ → refl)

      second : Coordinates 16 quadratic (EM∙ A 16)
      second = WordClasses.Step.raise A 7 6 linear quadratic (Shift.On.shift 8 6 A (cup 8 8))
        (Shift.On.shifts 8 6 A (cup 8 8)) (λ f w x → With.At.add A 15 f _ _) eight

      abstract
        basis : Coordinates 24 t (EM∙ A 24)
        basis = transport-coordinates encode 24 cubic (EM∙ A 24)
          (WordClasses.Step.raise A 7 14 quadratic cubic (Shift.On.shift 8 14 A (cup 8 16))
            (Shift.On.shifts 8 14 A (cup 8 16)) (λ f w x → With.At.add A 23 f _ _) second)

    H = coHomGr 24 (S₊ 24)
    e = Hⁿ-Sⁿ≅ℤ 23
    d = GroupIso→GroupHom e
    abstract
      cancel : (x : fst H) → pos 3 ℤ[ H ]· x ≡ S.∣ (λ _ → 0ₖ 24) ∣₂ →
        x ≡ S.∣ (λ _ → 0ₖ 24) ∣₂
      cancel x p = sym (Iso.ret (fst e) x) ∙ cong (Iso.inv (fst e))
        (·suc→0 (fst d x) 2 (·Comm _ _ ∙ ℤ·≡· (pos 3) _
          ∙ sym (homPresℤ· d x (pos 3)) ∙ cong (fst d) p ∙ IsGroupHom.pres1 (snd d))
          ∙ sym (IsGroupHom.pres1 (snd d))) ∙ Iso.ret (fst e) _

      sphere : (w : S₊ 24 → K) → Null (triple ∘ w) → Null w
      sphere w p = T.map (0ₖ 24 ,_) (Iso.fun S.PathIdTrunc₀Iso
        (cancel S.∣ w ∣₂ (cong S.∣_∣₂ (funExt λ x → cong (w x +ₖ_) (cong (w x +ₖ_) (rUnitₖ 24 (w x))))
          ∙ T.rec (S.squash₂ _ _) (λ { (v , q) → cong S.∣_∣₂ q
            ∙ T.rec (S.squash₂ _ _) (λ r → cong S.∣_∣₂ (funExt λ _ → r))
              (inhabited (isConnectedSubtr 1 23 (isConnectedPath 24 (isConnectedKn 23) v (0ₖ 24)))) }) p)))

  module On (h : U → V) (p : S.∣ u ∘ h ∣₂ ≡ S.∣ quadratic ∘ fst encode ∣₂)
    (j : S₊ 8 → fiber h refl) (cj : isConnectedFun 23 j) (c : fiber h refl) where
    private
      F = fiber h refl
      module R = EighthTransgression.On j c

      abstract
        product : S.∣ (λ w → linear (fst encode w) ⌣ₖ u (h w)) ∣₂ ≡ S.∣ triple ∘ t ∣₂
        product = cong (S.∣ linear ∘ fst encode ∣₂ ⌣_) p
          ∙ cong (S.map (_∘ fst encode)) Product.mixed

        vanish : (u refl ≡ 0ₖ 16) → (x : F) → linear (fst encode (fst x)) ⌣ₖ u (h (fst x)) ≡ 0ₖ 24
        vanish b x = cong (linear (fst encode (fst x)) ⌣ₖ_) (cong u (snd x) ∙ b)
          ∙ ⌣ₖ-0ₖ 8 16 (linear (fst encode (fst x)))

        zero : S.∣ triple ∘ t ∘ fst ∣₂ ≡ S.∣ (λ (_ : F) → 0ₖ 24) ∣₂
        zero = cong (S.map (λ (w : U → K) → (λ (x : F) → w (fst x)))) (sym product)
          ∙ T.rec (S.squash₂ _ _) (λ b → cong S.∣_∣₂ (funExt (vanish b)))
            (inhabited (isConnectedSubtr 1 15 (isConnectedPath 16 (isConnectedKn 15) (u refl) (0ₖ 16))))

        quiet : R.Quiet (t ∘ fst)
        quiet = R.Post.reflect triple (t ∘ fst) sphere
          (T.rec (R.prop _) (λ q → subst R.Quiet (sym q) (R.constant (isConnectedKn 23) (0ₖ 24)))
            (Iso.fun S.PathIdTrunc₀Iso zero))

    abstract
      factor : (A : AbGroup ℓ-zero) (g : U → EM A 24) →
        T.∥ Σ[ k ∈ (K → EM A 24) ] (k ∘ t ≡ g) ∥₁
      factor A g = T.map (fst (invEq b S.∣ g ∣₂) ,_)
        (Iso.fun S.PathIdTrunc₀Iso (secEq b S.∣ g ∣₂))
        where
        b : (coHomK-ptd 24 →∙ EM∙ A 24) ≃ S.∥ (U → EM A 24) ∥₂
        b = realize 24 t (EM∙ A 24) , Basis.basis A

      pull : (A : AbGroup ℓ-zero) (g : U → EM A 24) → R.Quiet (g ∘ fst)
      pull A g = T.rec (R.prop _) (λ { (k , q) → subst R.Quiet
        (cong (λ (w : U → EM A 24) (x : F) → w (fst x)) q)
        (R.Post.preserve k (t ∘ fst) (isConnectedKn 23) (isConnectedEM {G' = A} 24) quiet) })
        (factor A g)

      every : (A : AbGroup ℓ-zero) (f : F → EM A 24) → R.Quiet f
      every A f = T.rec (R.prop f) (λ { (g , w) → subst R.Quiet (funExt w) (pull A g) })
        (LoopFibreExtension.On.extend 8 15 10 h j (isConnectedFunSubtr 10 13 j cj)
          (isConnectedFunSubtr 26 6 _ (isConnectedσ 15 {A = S₊∙ 16} (sphereConnected 16)))
          (isConnectedEM {G' = A} 24) (isConnectedSubtr 11 14 (isConnectedEM {G' = A} 24))
          (hLevelEM A 24) f)

private module EighthFibreGap where
  -- A degree-twenty-three class is detected by maps to EM spaces after
  -- killing π₂₂. The correction from π₂₃(S²²) has exponent two
  -- and is also annihilated by three since precomposition with
  -- a suspension is additive.
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
  open import Cubical.Foundations.Univalence using (ua)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
  open import Cubical.HITs.Susp using (Susp; Susp∙; suspFun∙; north; south; merid)
  import Cubical.HITs.Pushout as P
  import Cubical.HITs.Truncation as Tr
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; isInKer)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import SyntheticGeometry.Cellular.EMRecognition using (connected-truncated-model)
  open import StableStems.ClassicalLow using (first)
  import StableStems.Range as Range
  import StemSeven.EtaPre as Pre
  open import StemSeven.TorsionTransfer using (inverse)
  open import StemSeven.Cyclic120 using (module Chart)
  open import SuspendedClasses using (normalize; step)
  open import HopfKernel.AttachmentKernel using (post-surjective; post-injective)
  open import CellObstruction using (Null; pointed)
  open import EighthTransgression using (cap)
  open import TripleCriterion using (higher)
  import FibreConeExcision
  open IsGroupHom using (pres1)

  module On (G : Pointed₀) where
    Vanishes : Type₀ → Type₀
    Vanishes Z = (a b : Z) (r : typ G → a ≡ b) (v : S₊ 23 → typ G) → Null (cap (r ∘ v))

    module Detect (vanish : (A : AbGroup ℓ-zero) → Vanishes (EM A 24))
      (Y : Pointed₀) (c : isConnected 24 (typ Y)) (f : G →∙ Y) where
      private
        U = Susp∙ (typ Y)
        Z : Pointed₀
        Z = Tr.hLevelTrunc 26 (typ U) , Tr.∣ north ∣ₕ
        t : U →∙ Z
        t = Tr.∣_∣ₕ , refl
        ct : isConnectedFun 26 (fst t)
        ct = elim.isConnectedPrecompose (fst t) 26 (λ P → Tr.elim (λ x → snd (P x)) , λ _ → refl)
        cZ : isConnected 25 (typ Z)
        cZ = isConnectedFun→isConnected 25 (isConnectedFunCancel (fst t) (λ _ → tt) 24
          (isConnectedFunSubtr 24 2 (fst t) ct) (isConnected→isConnectedFun 25 (isConnectedSusp 24 c)))
        model = connected-truncated-model 22 Z cZ (Tr.isOfHLevelTrunc 26)
        zero : Vanishes (typ Z)
        zero = subst Vanishes (ua (fst (snd model))) (vanish (fst model))
        e = step Y 22 22 c (21 , refl)

        abstract
          suspended : (v : S₊∙ 23 →∙ G) →
            S.∣ suspFun∙ (fst (f ∘∙ v)) ∣₂ ≡ 1π' 24
          suspended v = post-injective 23 t ct _ (pointed (t ∘∙ suspFun∙ (fst (f ∘∙ v)))
            (subst Null (funExt λ { north → refl ; south → refl ; (merid x i) → refl })
              (zero (fst t north) (fst t south) (λ x → cong (fst t) (merid (fst f x))) (fst v))))

      abstract
        kernel : (x : π' 23 G) → isInKer (π'∘∙Hom 22 f) x
        kernel = S.elim (λ _ → S.isSetPathImplicit) λ v → sym (retEq (fst e) _)
          ∙ cong (invEq (fst e)) (cong S.∣_∣₂ (sym (normalize 22 (f ∘∙ v)))
            ∙ suspended v ∙ sym (pres1 (snd e))) ∙ retEq (fst e) _

    H = π'Gr 21 G
    K = π'Gr 22 G

    private
      module Attach (cg : isConnected 23 (typ G))
        (vanish : (A : AbGroup ℓ-zero) → Vanishes (EM A 24))
        (e : GroupEquiv (ℤGroup/ 3) H) (w : S₊∙ 22 →∙ G)
        (g : S.∣ w ∣₂ ≡ Chart.generator 2 H e) where
        cw : isConnectedFun 22 (fst w)
        cw = isConnectedFunCancel' (fst w) (λ _ → tt) 22
          (isConnected→isConnectedFun 23 cg)
          (isConnected→isConnectedFun 22 (isConnectedSubtr 22 1 (sphereConnected 22)))
        module C = FibreConeExcision.Attachment 22 22 2 refl (sphereConnected 22)
          w (isConnectedFunSubtr 3 19 (fst w) cw)
        open C using (Y; j)
        L = π'Gr 21 Y
        i = π'∘∙Hom 21 j
        module Eta = Range.Stem 1
        η = fst (Eta.step 18)
        post = π'∘∙Hom 22 w
        abstract
          base : isInKer i (Chart.generator 2 H e)
          base = cong (fst i) (sym g)
            ∙ pointed (j ∘∙ w) T.∣ pt Y , funExt (λ x → sym (P.push x)) ∣₁

          collapse : (x : fst H) → isInKer i x
          collapse x = let d = pos (fst (invEq (fst e) x)) in
            cong (fst i) (sym (Chart.generates 2 H e x))
            ∙ homPresℤ· i _ d ∙ cong (d ℤ[ L ]·_) base ∙ rUnitℤ· L d

          connected : isConnected 24 (typ Y)
          connected = higher Y 21 (isConnectedCofib 21 cw) (1π' 22 , λ y →
            T.rec (S.squash₂ _ _) (λ { (x , q) → sym (collapse x) ∙ q })
              (post-surjective 21 j (inrConnected 23 (λ _ → tt) (fst w)
                (isConnected→isConnectedFun 23 (sphereConnected 22))) y))

          three : (v : fst (Eta.G 18)) → pos 3 ℤ[ K ]· fst post (fst η v) ≡ 1π' 23
          three = S.elim (λ _ → S.isSetPathImplicit) λ β →
            sym (homPresℤ· (Pre.With.At.by β G) S.∣ w ∣₂ (pos 3))
            ∙ cong (fst (Pre.With.At.by β G)) (Chart.period 2 H e S.∣ w ∣₂)
            ∙ pres1 (snd (Pre.With.At.by β G))

          correction : (v : fst (Eta.G 19)) → isInKer post v
          correction v = sym (snd (inverse 2 3 1 1 refl) K (fst post v)
            (sym (homPresℤ· post v (pos 2)) ∙ cong (fst post) (Chart.period 1 _ (first 19) v)
              ∙ pres1 (snd post)))
            ∙ cong (pos 1 ℤ[ K ]·_) (cong (pos 3 ℤ[ K ]·_) (cong (fst post) (sym (secEq η v)))
              ∙ three (invEq η v)) ∙ rUnitℤ· K (pos 1)

          trivial : (x : fst K) → x ≡ 1π' 23
          trivial x = T.rec (S.squash₂ _ _) (λ { (v , q) → sym q ∙ correction v })
            (C.kernel x (Detect.kernel vanish Y connected j x))

      representative : (x : fst H) → T.∥ Σ[ w ∈ (S₊∙ 22 →∙ G) ] S.∣ w ∣₂ ≡ x ∥₁
      representative = S.elim (λ _ → isProp→isSet T.squash₁) λ w → T.∣ w , refl ∣₁

    abstract
      trivial : isConnected 23 (typ G) → T.∥ GroupEquiv (ℤGroup/ 3) H ∥₁ →
        ((A : AbGroup ℓ-zero) → Vanishes (EM A 24)) →
        (x : fst K) → x ≡ 1π' 23
      trivial cg chart vanish x = T.rec (S.squash₂ _ _) (λ e →
        T.rec (S.squash₂ _ _) (λ { (w , g) → Attach.trivial cg vanish e w g x })
          (representative (Chart.generator 2 H e))) chart

open import Cubical.Foundations.Isomorphism using (invIso)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.Data.Sigma using (fiberProjIso)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import FibreCohomology using (fibre; down)
open import SixFibreDetection using (All; detect)
open import EightLetterComparison using (James; Agreement)
import EightLetterFibre as F₀
import EightLetterRestriction as R
import EightLetterColumns
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; hLevelEM)
import Cubical.HITs.Truncation as Tr
import TripleCriterion
import EighthTransgression

private
  module Acyclic (Y : Pointed₀) (c : isConnected 3 (typ Y)) where
    abstract
      raise : (n : ℕ) → All Y (suc n) → isConnected (suc (suc (suc n))) (typ Y)
      raise zero a = c
      raise (suc n) a = TripleCriterion.higher Y (suc n)
        (raise n (λ U → down U (suc n) (a U))) (detect (suc n) Y c a)

open F₀ using (X)
module On (h : James) (p : Agreement h) where
  open F₀.On h p using (module F; module G; j)
  private module Read = EighthFibreGap.On G.fib
  private
    comparison = EightLetterColumns.On.embedding h (snd p)
    abstract
      projection : isConnectedFun 16 (λ (a : typ F.fib) → fst a)
      projection x = isConnectedRetractFromIso 16
        (invIso (fiberProjIso _ (λ x → fst h x ≡ refl) x))
        (isConnectedPath 16 (isConnectedPath 17 (sphereConnected 17) _ _) _ _)

      first : isConnected 9 (typ F.fib)
      first = connectedFunPresConnected 9 {f = fst}
        (isConnectedPath 9 (sphereConnected 9) _ _) (isConnectedFunSubtr 9 7 _ projection)

      second : isConnected 15 (typ G.fib)
      second = isConnectedFunCancel' (fst j) fst 15 projection
        (isConnectedFunSubtr 15 1 _ (isConnectedσ 7 {A = X} (sphereConnected 8))) (pt F.fib)

      acyclic : All G.fib 21
      acyclic B = fibre (fst j) (isConnectedSubtr 3 6 first) B 21
        (isEquiv→isEmbedding (R.restriction (fst h) refl (fst j) (λ _ → refl)
          B 22 (comparison B))) (pt F.fib)

      connected : isConnected 23 (typ G.fib)
      connected = Acyclic.raise G.fib (isConnectedSubtr 3 12 second) 20 acyclic

    c = pt F.fib
    cj : isConnectedFun 23 (fst j)
    cj y = Tr.rec isPropIsContr (λ q → subst (λ z → isConnected 23 (fiber (fst j) z)) q connected)
      (fst (isConnectedPath 1 (isConnectedSubtr 2 7 first) c y))
  stage-connectivity : isConnected 23 (typ G.fib)
  stage-connectivity = connected

  stage-map : isConnectedFun 23 (fst j)
  stage-map = cj

  target-connectivity : isConnected 9 (typ F.fib)
  target-connectivity = first

  private
    module C = EighthCubic.On (fst h) (snd p) (fst j) cj c
    module L = EighthTransgression.On (fst j) c
    abstract
      vanishes : (B : AbGroup ℓ-zero) → Read.Vanishes (EM B 24)
      vanishes B a z r = M.vanishing (C.every B M.class)
        where
        module M = L.Test cj (isConnectedSubtr 4 5 first) (hLevelEM B 24) a z r

  abstract
    gap : T.∥ GroupEquiv (ℤGroup/ 3) Read.H ∥₁ → isContr (π' 23 G.fib)
    gap chart = 1π' 23 , λ x → sym (Read.trivial connected chart vanishes x)
