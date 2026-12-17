{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CubicRelative where

private
  module CubicRaise where
    -- The cubic fibre has no cohomology in degrees eleven to fourteen.
    -- Removing the eight-dimensional bottom stage gives an object
    -- fourteen-connected in the classical indexing convention.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv
    import Cubical.Data.Sigma
    open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoToEquiv)
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.HLevels
    open import Cubical.Data.Nat using (ℕ; suc; _+_)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
    open import Cubical.HITs.Susp using (toSusp)
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.Truncation as Tr
    import Cubical.HITs.Pushout as P
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Algebra.AbGroup.Base using (AbGroup)
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
    open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
    open import SyntheticGeometry.Cellular.EMRecognition using (connected-truncated-model)
    import SyntheticGeometry.Cellular.HomotopyDimension as Dim
    open import SyntheticGeometry.ConnectedCover using (truncation-unit-connected)

    Zero : (n : ℕ) (X : Type₀) → Type₁
    Zero n X = (A : AbGroup ℓ-zero) (g : X → EM A n) →
      T.∥ g ≡ (λ _ → pt (EM∙ A n)) ∥₁

    module Raise {A F : Type₀} (j : A → F) (dim : Dim.Dimension ℓ-zero 8 A) (m : ℕ)
      (low : isConnected (12 + m) (P.cofib j)) (zero : Zero (11 + m) F) where
      private
        X = P.cofib j
        n = 11 + m
        Y : Pointed₀
        Y = Tr.∥ X ∥ (13 + m) , Tr.∣ P.inl tt ∣ₕ
        t : X → typ Y
        t = Tr.∣_∣ₕ
        cy : isConnected (12 + m) (typ Y)
        cy = isOfHLevelRespectEquiv 0 (isoToEquiv (Tr.truncOfTruncIso (12 + m) 1)) low
        abstract
          chart : Σ[ G ∈ AbGroup ℓ-zero ] (EM∙ G n ≃∙ Y)
          chart = connected-truncated-model (9 + m) Y cy (Tr.isOfHLevelTrunc (13 + m))
        e = fst (snd chart)
        b = fst e (pt (EM∙ (fst chart) n))

        module Patch (w : (z : F) → b ≡ t (P.inr z)) where
          Face = b ≡ t (P.inl tt)
          match : (a : A) (p : Face) → Type₀
          match a p = PathP (λ i → b ≡ t (P.push a i)) p (w (j a))
          patch : (p : Face) → ((a : A) → match a p) → (x : X) → b ≡ t x
          patch p l (P.inl _) = p
          patch p l (P.inr z) = w z
          patch p l (P.push a i) = l a i
          all : T.∥ ((x : X) → b ≡ t x) ∥₁
          all = T.rec T.squash₁ (λ p → T.map (patch p)
            (dim (λ a → match a p) (λ a → isConnectedSubtr' (1 + m) 9
              (isConnectedPathP (10 + m) {A = λ i → b ≡ t (P.push a i)} (isConnectedPath (11 + m) cy b _) p (w (j a))))))
            (Dim.inhabited (isConnectedSubtr' (10 + m) 1 (isConnectedPath (11 + m) cy b (t (P.inl tt)))))

      abstract
        contract : ((x : X) → b ≡ t x) → isContr (typ Y)
        contract h = b , Tr.elim (λ x → isOfHLevelPath (13 + m)
          (Tr.isOfHLevelTrunc (13 + m)) b x) h

        raise : isConnected (13 + m) X
        raise = T.rec isPropIsContr conclude (zero (fst chart) (invEq e ∘ t ∘ P.inr))
          where
          conclude : invEq e ∘ t ∘ P.inr ≡ (λ _ → pt (EM∙ (fst chart) n)) → isContr (typ Y)
          conclude p = T.rec isPropIsContr contract (Patch.all w)
            where
            w : (z : F) → b ≡ t (P.inr z)
            w z = cong (fst e) (sym (funExt⁻ p z)) ∙ secEq e _

private
  module CubicExponent where
    -- The first Postnikov section detects the exponent of the image
    -- even when the map to the quotient has no chosen section.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Isomorphism using (isoToEquiv)
    open import Cubical.Foundations.HLevels
    open import Cubical.Foundations.Equiv
    open import Cubical.Data.Int.Base using (pos)
    import Cubical.HITs.Truncation as Tr
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import Cubical.Algebra.AbGroup.Base using (AbGroup)
    open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
    open import Cubical.Homotopy.Connected
    open import SyntheticGeometry.Cellular.EMRecognition using (connected-truncated-model)
    open import SyntheticGeometry.ConnectedCover using (truncation-unit-connected)
    open import HopfKernel.AttachmentKernel using (post-injective)
    open import CubicColumn using (quad)
    open import CubicQuad using (module Add)

    module Detection {F Q : Pointed₀} (j : F →∙ Q) (cq : isConnected 16 (typ Q))
      (kill : (G : AbGroup ℓ-zero) (g : typ F → EM G 15) →
        T.∥ quad G 15 ∘ g ≡ (λ _ → pt (EM∙ G 15)) ∥₁) where
      private
        Y : Pointed₀
        Y = Tr.∥ typ Q ∥ 17 , Tr.∣ pt Q ∣ₕ
        truncate : Q →∙ Y
        truncate = Tr.∣_∣ₕ , refl
        cy : isConnected 16 (typ Y)
        cy = isOfHLevelRespectEquiv 0 (isoToEquiv (Tr.truncOfTruncIso 16 1)) cq
        abstract
          chart : Σ[ G ∈ AbGroup ℓ-zero ] (EM∙ G 15 ≃∙ Y)
          chart = connected-truncated-model 13 Y cy (Tr.isOfHLevelTrunc 17)
        G = fst chart
        e = fst (snd chart)
        test : Q →∙ EM∙ G 15
        fst test = invEq e ∘ fst truncate
        snd test = cong (invEq e) (sym (snd (snd chart))) ∙ retEq e _
        ct : isConnectedFun 17 (fst test)
        ct = isConnectedComp _ _ 17 (isEquiv→isConnected _ (snd (invEquiv e)) _)
          (truncation-unit-connected 17)
      abstract
        annihilate : (x : π' 15 F)
          → fst (π'∘∙Hom 14 j) (pos 4 ℤ[ π'Gr 14 F ]· x) ≡ 1π' 15
        annihilate x = homPresℤ· (π'∘∙Hom 14 j) x (pos 4) ∙ post-injective 14 test ct _
          (homPresℤ· (π'∘∙Hom 14 test) _ (pos 4)
          ∙ Add.kill G j test (kill G (fst test ∘ fst j)) x)

private
  module CubicGap where
    -- A first application of excision improves the connectivity of
    -- the bottom-stage inclusion, putting π₁₅ in the exact range.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoToIsEquiv)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Sigma using (_×_; fiberProjIso)
    open import Cubical.Data.Unit using (Unit; tt)
    import Cubical.HITs.Pushout as P
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
    open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
    open import Cubical.Algebra.Group.Morphisms using (isInIm)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
    import FibreConeExcision

    module Bottom {A Z : Pointed₀} (h : A →∙ Z)
      (cA : isConnected 5 (typ A)) (ch : isConnectedFun 11 (fst h))
      (cq : isConnected 16 (P.cofib (fst h))) where
      private
        module BM = BlakersMassey□ (λ _ → tt) (fst h) 4 10
          (isConnected→isConnectedFun _ cA) ch
        H : typ Z → Type₀
        H z = BM.PushoutPath× (tt , z)
        reverse : Iso (Σ (Unit × typ Z) BM.PushoutPath×) (Σ (typ Z) H)
        Iso.fun reverse ((tt , z) , p) = z , p
        Iso.inv reverse (z , p) = (tt , z) , p
        Iso.sec reverse _ = refl
        Iso.ret reverse _ = refl
        abstract
          stronger : isConnectedFun 13 (fst h)
          stronger = isConnectedComp fst _ 13
            (λ z → isConnectedRetractFromIso 13 (invIso (fiberProjIso _ H z))
              (isConnectedSubtr 13 2 (isConnectedPath 15 cq _ _)))
            (isConnectedComp (Iso.fun reverse) BM.toPullback 13
              (isEquiv→isConnected _ (isoToIsEquiv reverse) _)
              (isConnectedFunSubtr 13 1 _ BM.isConnected-toPullback))
      module Ex = FibreConeExcision.Attachment 14 4 12 refl cA h stronger

-- Compare the second James stage with the fibre of a normalized
-- cubic invariant. The first possible discrepancy contributes
-- only fourth torsion, by the mixed cup computation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Equiv using (invEquiv)
open import Cubical.Foundations.Isomorphism using (invIso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (fiberProjIso)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSusp)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Morphisms using (isInKer; isInIm)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.JamesDimension using (dim-stage₂)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
import StemSeven.JamesReading as J
import JamesFibreComparison as Lift
open import CubicColumn using (Map; Agreement)
open CubicRaise using (module Raise)
import CubicZero
import CubicObstruction

private
  abstract
    connected : isConnected 5 (typ J.stage)
    connected = connectedFunPresConnected 5 {f = fst J.read-word}
      (isConnectedPath 5 (sphereConnected 5) _ _)
      (isConnectedFunSubtr 5 7 _ J.M.read-connected)

    dim : Dim.Dimension ℓ-zero 8 (typ J.stage)
    dim = Dim.along-equiv (invEquiv J.J₂.C≃J₂) dim-stage₂

  X = Ω (S₊∙ 5)
  Y = Ω (S₊∙ 13)
  B = π'∘∙Hom 14 J.read-word

module Relative (h : Map) (p : Agreement h) where
  private
    module L = π'LES h
    F = L.fib
    H = π'∘∙Hom 14 h
    Null = h ∘∙ J.read-word ≡ const∙ J.stage Y
    Bottom = (x : S₊ 4) → fst h (toSusp (S₊∙ 4) x) ≡ refl
    abstract
      project : isConnectedFun 12 (λ (a : typ F) → fst a)
      project x = isConnectedRetractFromIso 12
        (invIso (fiberProjIso _ (λ x → fst h x ≡ refl) x))
        (isConnectedPath 12 (isConnectedPath 13 (sphereConnected 13) _ _) _ _)
      stage : T.∥ Null ∥₁
      stage = T.map (λ q → →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt q))
        (dim _ λ x → isConnectedSubtr 9 3
          (isConnectedPath 12 (isConnectedPath 13 (sphereConnected 13) _ _) _ _))
      letter : T.∥ Bottom ∥₁
      letter = Dim.sphere 4 _ λ x → isConnectedSubtr 5 7
        (isConnectedPath 12 (isConnectedPath 13 (sphereConnected 13) _ _) _ _)

    module Compare (a : Bottom) (q : Null) where
      j : S₊ 4 → typ F
      j x = toSusp (S₊∙ 4) x , a x
      i : J.stage →∙ F
      i = Lift.FibreLift.lift h J.read-word q

      abstract
        cj : isConnectedFun 8 j
        cj = isConnectedFunCancel' j fst 8 (isConnectedFunSubtr 9 3 fst project)
          (isConnectedσ 3 (sphereConnected 4))
        ci : isConnectedFun 11 (fst i)
        ci = isConnectedFunCancel' (fst i) fst 11 project
          (isConnectedFunSubtr 11 1 _ J.M.read-connected)

      module M = CubicZero.Fibre h p (pt F) j (λ _ → refl) cj
      abstract
        cq : isConnected 16 (P.cofib (fst i))
        cq = Raise.raise (fst i) dim 3 (Raise.raise (fst i) dim 2
          (Raise.raise (fst i) dim 1 (Raise.raise (fst i) dim 0
            (isConnectedCofib 10 {f = fst i} ci) M.eleven) M.twelve)
          M.thirteen) M.fourteen

      module Ex = CubicGap.Bottom.Ex i connected ci cq
      module Det = CubicExponent.Detection Ex.j cq
        (λ G → CubicObstruction.At.Using.null h p G j (λ _ → refl) cj)

      abstract
        agrees : (v : π' 15 J.stage)
          → fst (L.fib→A 14) (fst (π'∘∙Hom 14 i) v) ≡ fst B v
        agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl)

        reduce : (x : π' 15 X) → isInKer H x → isInIm B (pos 4 ℤ[ π'Gr 14 X ]· x)
        reduce x k = T.rec T.squash₁ (λ { (v , t) → T.map
          (λ { (w , e) → w , sym (agrees w) ∙ cong (fst (L.fib→A 14)) e
            ∙ homPresℤ· (L.fib→A 14) v (pos 4) ∙ cong (pos 4 ℤ[ π'Gr 14 X ]·_) t })
          (Ex.kernel _ (Det.annihilate v)) }) (L.Ker-A→B⊂Im-fib→A 14 x k)

  abstract
    bound : (x : π' 15 X) → isInKer H x → isInIm B (pos 4 ℤ[ π'Gr 14 X ]· x)
    bound x k = T.rec T.squash₁ (λ a → T.rec T.squash₁
      (λ q → Compare.reduce a q x k) stage) letter
