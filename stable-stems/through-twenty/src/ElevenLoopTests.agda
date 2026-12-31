{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ElevenLoopTests where

-- Transfer the degree-23 and degree-24 tests to the looped James
-- stage. In particular any injective binary detector is enough.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupIso→GroupHom; GroupEquiv→GroupHom; invGroupIso)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfStable.Connectivity using (connected-pi'-contractible)
open import HopfKernel.AttachmentKernel using (post-surjective; post-injective)
open import TwelfthLoopDescent using (Source; Target)
open import LoopCorrection using (Z; test; unit; factor)
open import ElevenLoopRim using (G; read; high; module E; η)
open import LoopResidual using (post)
open import StableStems.ClassicalLow using (first)
import EtaAdjointBoundary
import StemSeven.EtaPre as Pre
import AdditiveAdjunction
open ST using (∣_∣₂)
open IsGroupHom

W = π'Gr 20 Z
Y = π'Gr 21 Z
X = π'Gr 21 G
V = π'Gr 23 (S₊∙ 12)
K = π'Gr 21 Source

private
  module A = AdditiveAdjunction.On.At (S₊∙ 12)
  module C = AdditiveAdjunction.On.At (Ω (S₊∙ 12))
  j = π'∘∙Hom 21 test
  pre = Pre.With.At.by (η 19) (S₊∙ 12)

  abstract
    connected : isConnectedFun 24 (fst unit)
    connected = elim.isConnectedPrecompose (fst unit) 24
      (λ P → Tr.elim (λ x → P x .snd) , λ _ → refl)

    bottom : isContr (π' 10 Z)
    bottom = connected-pi'-contractible {A = Z} 9
      (isConnectedFun→isConnected 12 (isConnectedFunCancel (fst unit) (λ _ → tt) 11
        (isConnectedFunSubtr 11 13 _ connected)
        (isConnected→isConnectedFun 12 (isConnectedSubtr 12 9 (sphereConnected 20)))))

    binary : (e : GroupEquiv (ℤGroup/ 2) Y) (x : fst Y) → ¬ (x ≡ 1π' 22) →
      (y : fst Y) → (P : fst Y → Type₀) → P (1π' 22) → P x → P y
    binary e x nz y P base mark = subst P (secEq (fst e) y)
      (ℤ/2-elim {A = λ i → P (fst (fst e) i)}
        (subst P (sym (pres1 (snd e))) base)
        (subst P (sym one) mark) (invEq (fst e) y))
      where
      one : fst (fst e) (1 , tt) ≡ x
      one = ℤ/2-elim {A = λ i → fst (fst e) i ≡ x → fst (fst e) (1 , tt) ≡ x}
        (λ t → Empty.rec (nz (sym t ∙ pres1 (snd e)))) (λ t → t)
        (invEq (fst e) x) (secEq (fst e) x)

    injects : (v : Source →∙ Z) → isInjective (π'∘∙Hom 21 v) → isInjective j
    injects v i x t = T.rec (ST.squash₂ _ _) (λ p → use (factor (Tr.isOfHLevelTrunc 24) v p))
      (Iso.fun ST.PathIdTrunc₀Iso (isContr→isProp bottom
        ∣ v ∘∙ toSuspPointed (S₊∙ 10) ∣₂ (1π' 10)))
      where
      use : Σ[ h ∈ (Z →∙ Z) ] h ∘∙ test ≡ v → x ≡ 1π' 22
      use (h , p) = i x (cong (λ g → fst (π'∘∙Hom 21 g) x) (sym p) ∙ post 21 h test x
        ∙ cong (fst (π'∘∙Hom 21 h)) t ∙ pres1 (snd (π'∘∙Hom 21 h)))

    bit : (x : fst (ℤGroup/ 2)) → pos 2 ℤ[ ℤGroup/ 2 ]· x ≡ (0 , tt)
    bit = ℤ/2-elim {A = λ x → pos 2 ℤ[ ℤGroup/ 2 ]· x ≡ (0 , tt)} refl refl

abstract
  small : (z : fst W) → pos 2 ℤ[ W ]· z ≡ 1π' 21
  small z = T.rec (ST.squash₂ _ _) (λ { (v , t) → cong (pos 2 ℤ[ W ]·_) (sym t)
      ∙ sym (homPresℤ· m v (pos 2)) ∙ cong (fst m)
        (cong (pos 2 ℤ[ π'Gr 20 (S₊∙ 20) ]·_) (sym (secEq (fst e) v))
         ∙ sym (homPresℤ· l (invEq (fst e) v) (pos 2)) ∙ cong (fst l) (bit (invEq (fst e) v))
         ∙ pres1 (snd l)) ∙ pres1 (snd m) })
    (post-surjective 20 unit (isConnectedFunSubtr 22 2 _ connected) z)
    where
    e : GroupEquiv (ℤGroup/ 2) (π'Gr 20 (S₊∙ 20))
    e = first 17
    l : GroupHom (ℤGroup/ 2) (π'Gr 20 (S₊∙ 20))
    l = GroupEquiv→GroupHom e
    m : GroupHom (π'Gr 20 (S₊∙ 20)) W
    m = π'∘∙Hom 20 unit

  onto : GroupEquiv (ℤGroup/ 2) Y → (x : fst K) → ¬ (x ≡ 1π' 22) →
    (v : Source →∙ Z) → isInjective (π'∘∙Hom 21 v) → isSurjective j
  onto e x nz v i y = binary e (fst j x) (λ t → nz (injects v i x t)) y
    (isInIm j) T.∣ 1π' 22 , pres1 (snd j) ∣₁ T.∣ x , refl ∣₁

  exponent : ((x : fst V) → pos 2 ℤ[ V ]· x ≡ 1π' 24) →
    (x : fst X) → pos 2 ℤ[ X ]· x ≡ 1π' 22
  exponent two x = post-injective 21 read high _
    (homPresℤ· (π'∘∙Hom 21 read) x (pos 2)
      ∙ up (C.adj 21) (up (A.adj 22) two) (fst (π'∘∙Hom 21 read) x))
    where
    up : {M N : Cubical.Algebra.Group.Base.Group₀} → GroupIso M N →
      ((x : fst M) → pos 2 ℤ[ M ]· x ≡ GroupStr.1g (snd M)) →
      (y : fst N) → pos 2 ℤ[ N ]· y ≡ GroupStr.1g (snd N)
    up {M} {N} z b y = cong (pos 2 ℤ[ N ]·_) (sym (Iso.sec (fst z) y))
      ∙ sym (homPresℤ· (GroupIso→GroupHom z) (Iso.inv (fst z) y) (pos 2))
      ∙ cong (Iso.fun (fst z)) (b _) ∙ pres1 (snd z)

  live : ¬ ((x : π' 23 (S₊∙ 12)) → isInKer pre x) →
    ¬ ((x : π' 21 G) → isInKer (E.At.by G) x)
  live nz zero = nz λ x → T.rec (ST.squash₂ _ _) (λ { (y , p) →
    sym (Iso.ret (fst (A.adj 22)) _)
      ∙ cong (Iso.inv (fst (A.adj 22))) (sym (Iso.ret (fst (C.adj 21)) _)
        ∙ cong (Iso.inv (fst (C.adj 21)))
          (cong (Iso.fun (fst (C.adj 21))) (EtaAdjointBoundary.With.down (η 19) (S₊∙ 12) x)
          ∙ EtaAdjointBoundary.With.down (η 18) (Ω (S₊∙ 12)) (Iso.fun (fst (A.adj 21)) x)
          ∙ cong (fst (E.At.by Target)) (sym p) ∙ sym (E.commute read y)
          ∙ cong (fst (π'∘∙Hom 21 read)) (zero y) ∙ pres1 (snd (π'∘∙Hom 21 read)))
        ∙ pres1 (snd (invGroupIso (C.adj 21))))
      ∙ pres1 (snd (invGroupIso (A.adj 22))) })
    (post-surjective 20 read (isConnectedFunSubtr 22 2 _ high)
      (Iso.fun (fst (C.adj 20)) (Iso.fun (fst (A.adj 21)) x)))
