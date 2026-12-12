{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JamesReversal where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import GridSphereReflection using (reflection)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim

private
  module JamesRim where
    -- Every rim over the reflected attaching map is freely homotopic
    -- to the original rim in the fibre of the bottom inclusion.
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.GroupoidLaws
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Nat.Properties using (snotz)
    open import Cubical.Data.Int using (ℤ; pos; abs; ·rCancel)
    open import Cubical.Data.Sigma using (ΣPathP)
    open import Cubical.HITs.Sn using (S₊; S₊∙; σS; ptSn; sphereConnected)
    open import Cubical.HITs.Sn.Multiplication using (sphere→Join; IsoSphereJoin)
    open import Cubical.HITs.Join using (join; inl; inr; push)
    open import Cubical.HITs.Wedge using (fold⋁)
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Whitehead using ([_∣_]-pre)
    open import Cubical.Homotopy.Group.Base
    open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
    open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; isInjective→isMono)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·)
    open import HopfKernel.AttachmentKernel using (post-surjective)
    import HopfKernel.WhiteheadSquare as Squares
    open Squares.Four using (whitehead-invariant)
    open import ReflectionHopfInvariant using (module Compare)
    import HopfKernel.Brunerie as B
    import StemSeven.JamesStage as J

    module W = B.Quaternionic
    module M = J.At 2
    K = join (S₊ 3) (S₊ 3)
    attach : K → S₊ 4
    attach = fold⋁ ∘ M.J₂.W

    rim₀ : K → fst M.Q.fib
    rim₀ j = attach j , sym (P.push j)

    private
      pre = [_∣_]-pre {n = 3} {m = 3} (idfun∙ M.X) (idfun∙ M.X)

      fold-to-pre : (x : join (S₊ 3) (S₊ 3))
        → fold⋁ (M.J₂.W x) ≡ fst pre x
      fold-to-pre (inl x) = refl
      fold-to-pre (inr x) = refl
      fold-to-pre (push a b i) j = helper j i
        where
        helper : cong (fold⋁ ∘ M.J₂.W) (push a b) ≡ (σS b ∙ refl) ∙ σS a ∙ refl
        helper = cong-∙∙ fold⋁ _ _ _ ∙ doubleCompPath≡compPath _ _ _
          ∙ cong₂ _∙_ (rUnit _) (sym (lUnit (σS a)) ∙ rUnit (σS a))

      rim = π'∘∙Hom 6 M.rim
      inc = M.Q.fib→A 6
      column = compGroupHom rim inc
      gen : π' 7 (S₊∙ 7)
      gen = ST.∣ idfun∙ _ ∣₂
      H = GroupHom-HopfInvariant-π' 2
      invariant = compGroupHom column H

      abstract
        gen-to-square : fst column gen ≡ W.square
        gen-to-square =
          cong (fst inc) (cong ST.∣_∣₂ (∘∙-idˡ M.rim))
          ∙ cong ST.∣_∣₂ (ΣPathP (funExt (λ a → fold-to-pre (sphere→Join 3 3 a)) , refl))

        injective : isInjective invariant
        injective x null = p ∙ cong (_ℤ[ π'Gr 6 (S₊∙ 7) ]· gen)
          (·rCancel (fst invariant gen) k (pos 0)
            (ℤ·≡· k (fst invariant gen) ∙ sym (homPresℤ· invariant gen k)
              ∙ cong (fst invariant) (sym p) ∙ null)
            (λ zero → snotz (sym whitehead-invariant
              ∙ cong abs (sym (cong (fst H) gen-to-square) ∙ zero))))
          where
          k : ℤ
          k = fst (πₙ'Sⁿ-gen-by-idfun 6 x)
          p : x ≡ (k ℤ[ π'Gr 6 (S₊∙ 7) ]· gen)
          p = snd (πₙ'Sⁿ-gen-by-idfun 6 x)

        detect : (x : π' 7 M.Q.fib) → fst H (fst inc x) ≡ fst H W.square
          → x ≡ ST.∣ M.rim ∣₂
        detect x q = PT.rec (ST.squash₂ _ _) (λ { (y , p) → sym p ∙ cong (fst rim)
          (isInjective→isMono invariant injective {x = y} {y = gen}
            (cong (fst H ∘ fst inc) p ∙ q ∙ sym (cong (fst H) gen-to-square)))
          ∙ cong ST.∣_∣₂ (∘∙-idˡ M.rim) })
          (post-surjective 6 M.rim (isConnectedFunSubtr 8 2 _ M.rim-connected) x)

        conn : isConnected 2 (fst M.Q.fib)
        conn = isConnectedFun→isConnected 2 (isConnectedFunCancel (fst M.rim) (λ _ → tt) 1
          (isConnectedFunSubtr 1 9 _ M.rim-connected)
          (isConnected→isConnectedFun 2 (isConnectedSubtr 2 6 (sphereConnected 7))))

        exact : (f : S₊∙ 7 →∙ M.Q.fib) → (fst ∘ fst f) ≡ fst reflection ∘ attach ∘ sphere→Join 3 3
          → ST.∣ f ∣₂ ≡ ST.∣ M.rim ∣₂
        exact f p = detect ST.∣ f ∣₂
            (cong (fst H) compare ∙ Compare.reflection-preserves-invariant W.w)
          where
          compare : fst inc ST.∣ f ∣₂ ≡ ST.∣ reflection ∘∙ W.w ∣₂
          compare = PT.rec (ST.squash₂ _ _) (λ r → cong ST.∣_∣₂ (ΣPathP (paths , r)))
            (Dim.inhabited (isConnectedPathP 1
              (isConnectedPath 2 (isConnectedSubtr 3 2 (sphereConnected 4)) _ _) _ _))
            where
            paths : (fst ∘ fst f) ≡ fst (reflection ∘∙ W.w)
            paths = p ∙ funExt (λ a → cong (fst reflection) (fold-to-pre (sphere→Join 3 3 a)))

    abstract
      rigid : (u : K → fst M.Q.fib) → (fst ∘ u) ≡ fst reflection ∘ attach
        → PT.∥ u ≡ rim₀ ∥₁
      rigid u p = PT.rec PT.squash₁ (λ q → PT.map
        (λ r → funExt (λ j → sym (cong u (Iso.ret (IsoSphereJoin 3 3) j))
          ∙ funExt⁻ (cong fst r) (Iso.fun (IsoSphereJoin 3 3) j)
          ∙ cong rim₀ (Iso.ret (IsoSphereJoin 3 3) j)))
        (Iso.fun ST.PathIdTrunc₀Iso (exact (u ∘ sphere→Join 3 3 , q)
          (cong (_∘ sphere→Join 3 3) p))))
        (Dim.inhabited (isConnectedPath 1 conn _ _))

-- Extension loop inversion through the second James stage. Prescribing
-- reflection on the bottom gives a reflected attaching rim. The Hopf
-- invariant of its first projection fixes its sign on the top cell.
open import Cubical.Foundations.Isomorphism using (invIso; isoToEquiv)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (+-comm)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected; σS; invSphere'≡; σ-invSphere)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Susp using (north; south)
open import Cubical.Homotopy.Loopspace using (Ω)
open JamesRim using (K; attach; rigid; rim₀; module M)
open import StemSeven.JamesTop using (collapse; Reversal; two-cosets; FibreDescent)
open import StemSeven.JamesThirdStem using (Third; EtaOnto; AtOne)
open import StemSeven.JamesFibre using (Map; Chart)
open import StemThree.FiniteFamilyBound using (Bound)
open import Cubical.Homotopy.Group.Base using (π')
import StemSeven.JamesThirdStem as Three
import StemSeven.JamesResidual as R

private
  open M using (stage; read)
  module Word = M.J₂.LoopComparison 4 (sphereConnected 4)
    (isConnectedSubtr 2 3 (subst (λ n → isConnected n (S₊ 4)) (+-comm 2 3) (sphereConnected 4)))

  D : fst stage → Type₀
  D z = Σ[ w ∈ fst stage ] fst read w ≡ sym (fst read z)

  cone : D (P.inl tt)
  cone = P.inl tt , snd read ∙ cong sym (sym (snd read))

  bottom : (x : S₊ 4) → D (P.inr x)
  bottom x = P.inr (fst reflection x) , Word.bottom-is-suspension-unit (fst reflection x)
    ∙ cong σS (invSphere'≡ x) ∙ σ-invSphere 3 x ∙ cong sym (sym (Word.bottom-is-suspension-unit x))

  Extension : Type₀
  Extension = (j : K) → PathP (λ i → D (P.push j i)) cone (bottom (attach j))

  abstract
    extend : PT.∥ Extension ∥₁
    extend = Dim.along-equiv (isoToEquiv (invIso (IsoSphereJoin 3 3))) (Dim.sphere 7)
      (λ j → PathP (λ i → D (P.push j i)) cone (bottom (attach j)))
      (λ j → isConnectedPathP 8 (isConnectedSubtr 9 3 (M.read-connected _)) _ _)

  top : fst M.Q.fib → Path (S₊ 8) north south
  top u = cong (fst collapse) (sym (snd u))

  module Choose (λ₀ : Extension) where
    section : (z : fst stage) → D z
    section (P.inl tt) = cone
    section (P.inr x) = bottom x
    section (P.push j i) = λ₀ j i

    reverse : stage →∙ stage
    reverse = (λ z → fst (section z)) , refl

    reflected : K → fst M.Q.fib
    reflected j = fst reflection (attach j) , λ i → fst (λ₀ j (~ i))

    positive : reflected ≡ rim₀ → collapse ∘∙ reverse ≡ collapse
    positive h k .fst (P.inl tt) = north
    positive h k .fst (P.inr _) = south
    positive h k .fst (P.push j i) = top (h k j) i
    positive h k .snd = sym (rUnit refl) k

    construct : PT.∥ Reversal ∥₁
    construct = PT.map (λ h → reverse , positive h , (λ z → snd (section z)))
      (rigid reflected refl)

abstract
  reversal : PT.∥ Reversal ∥₁
  reversal = PT.rec PT.squash₁ Choose.construct extend

  two : Third → FibreDescent → R.TwoCosets
  two e down l f = PT.rec PT.squash₁ (λ r → two-cosets e down r l f) reversal

  bound : (q : Map) → Chart q → (e : Third) → AtOne q e
    → FibreDescent → Bound 15 (π' 10 (S₊∙ 3)) → EtaOnto → Bound 120 (π' 14 (S₊∙ 7))
  bound q s e one down = Three.On.bound q s e one (two e down)
