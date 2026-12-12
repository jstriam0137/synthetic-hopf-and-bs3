{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module UnstableNineBoundary where

-- The first relative group after the bottom sphere in the fibre of
-- J₂(S⁴) → S⁸ is ℤ. Its boundary in π₁₀(S⁴) has image C₃.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat.Base using (suc)
open import Cubical.Data.Int using (ℤ; pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; rUnitℤ·; rUnitℤ·ℤ)
open import HopfKernel.AttachmentKernel using (post-surjective; post-injective)
open import StemSeven.JamesBottomConnectivity using (bottom-connected)
open import StemSeven.JamesInteger using (degree; u; normalized; number)
open import StemSeven.JamesThirdCell using (Nonzero; boundary; DegreeThree)
open import StemThree.CyclicCoordinateBound using (modulo; modulo-zero-multiple)
import StemSeven.JamesBottomLift as J
import StemSeven.JamesBottomCollapse as B
import StemSeven.JamesCyclicImage as Cyclic
import StemThree.CyclicPower as Power

A = π'Gr 9 (S₊∙ 4)
F = π'Gr 9 J.Q.fib
b : GroupHom A F
b = B.B.A→B 9

private
  open IsGroupHom
  bottom = B.bottom-comparison
  conn = B.bottom-comparison-connected
  V = π'Gr 9 B.L.fib
  p = B.L.fib→A 9

  bij : BijectionIso A V
  BijectionIso.fun bij = π'∘∙Hom 9 bottom
  BijectionIso.inj bij = post-injective 9 bottom (isConnectedFunSubtr 12 2 _ conn)
  BijectionIso.surj bij = post-surjective 9 bottom (isConnectedFunSubtr 11 3 _ conn)
  e = BijectionIsoToGroupEquiv bij
  forward = GroupEquiv→GroupHom e
  back = GroupEquiv→GroupHom (invGroupEquiv e)
  q = GroupEquiv→GroupHom (invGroupEquiv degree)

  δ : GroupHom ℤGroup A
  δ = compGroupHom (compGroupHom q boundary) back

  abstract
    triangle : (x : fst A) → fst p (fst forward x) ≡ fst b x
    triangle = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      cong ST.∣_∣₂ (sym (∘∙-assoc (fst , refl) bottom f)
        ∙ cong (_∘∙ f) (ΣPathP (refl , sym (rUnit refl))))

    three : DegreeThree → isInKer δ (pos 3)
    three = T.rec (ST.squash₂ _ _) λ { (k , r , _) →
      cong (fst back) (cong (fst boundary) (cong (fst q) (sym r)
        ∙ retEq (fst degree) (fst (B.L.A→B 10) k))
        ∙ B.L.Im-A→B⊂Ker-B→fib 9 _ T.∣ k , refl ∣₁) ∙ pres1 (snd back) }

    onto : (x : fst A) → isInKer b x → isInIm δ x
    onto x r = T.map (λ { (v , t) → fst (fst degree) v ,
      cong (fst back) (cong (fst boundary) (retEq (fst degree) v) ∙ t)
        ∙ retEq (fst e) x }) (B.L.Ker-fib→A⊂Im-B→fib 9 _ (triangle x ∙ r))

    null : (z : ℤ) → isInKer b (fst δ z)
    null z = sym (triangle (fst δ z)) ∙ cong (fst p) (secEq (fst e) (fst boundary (fst q z)))
      ∙ B.L.Im-B→fib⊂Ker-fib→A 9 _ T.∣ fst q z , refl ∣₁

abstract
  bs : isSurjective b
  bs = post-surjective 9 J.bottom bottom-connected

module Given (nz : Nonzero) (degree-three : DegreeThree) where
  private
    open IsGroupHom
    module M = GroupStr (snd A)
    x = fst δ (pos 1)

    abstract
      nonzero : x ≡ M.1g → Empty.⊥
      nonzero h = nz (cong (fst boundary) (sym (cong (fst q) (sym normalized) ∙ retEq (fst degree) u))
        ∙ sym (secEq (fst e) (fst boundary (fst q (pos 1))))
        ∙ cong (fst forward) h ∙ pres1 (snd forward))

      ratio : (z : ℤ) → fst δ z ≡ z ℤ[ A ]· x
      ratio z = cong (fst δ) (sym (rUnitℤ·ℤ z)) ∙ homPresℤ· δ (pos 1) z

      kernel : (z : ℤ) → isInKer (modulo 2) z → isInKer δ z
      kernel z p = let m , h = modulo-zero-multiple 2 z p in
        cong (fst δ) (sym h ∙ ℤ·≡· m (pos 3)) ∙ homPresℤ· δ (pos 3) m
          ∙ cong (m ℤ[ A ]·_) (three degree-three) ∙ rUnitℤ· A m

    module Powers = Power.Generated A x 2 (sym (ratio (pos 3)) ∙ three degree-three)
    module Mod = Cyclic.Argument (modulo 2) δ kernel

  a : GroupHom (ℤGroup/ 3) A
  a = Powers.hom

  abstract
    ai : isInjective a
    ai (0 , _) p = toℕ-injective {k = 3} refl
    ai (1 , _) p = Empty.rec (nonzero (sym (M.·IdR x) ∙ p))
    ai (2 , _) p = Empty.rec (nonzero (sym (M.·IdR x) ∙ pres· (snd a) (2 , tt) (2 , tt)
      ∙ cong₂ M._·_ p p ∙ M.·IdR _))
    ai (suc (suc (suc _)) , p) _ = Empty.rec p

    ba : (y : fst A) → isInKer b y → isInIm a y
    ba y p = T.map (λ { (z , h) → fst (modulo 2) z ,
      sym (ratio (pos (fst (fst (modulo 2) z))))
        ∙ Mod.transfer _ z (residue (fst (modulo 2) z)) ∙ h }) (onto y p)
      where
      residue : (i : Fin 3) → fst (modulo 2) (pos (fst i)) ≡ i
      residue (0 , _) = toℕ-injective {k = 3} refl
      residue (1 , _) = toℕ-injective {k = 3} refl
      residue (2 , _) = toℕ-injective {k = 3} refl
      residue (suc (suc (suc _)) , p) = Empty.rec p

    ab : (y : fst A) → isInIm a y → isInKer b y
    ab y = T.rec (ST.squash₂ _ _) λ { (i , p) →
      cong (fst b) (sym p ∙ sym (ratio (pos (fst i)))) ∙ null (pos (fst i)) }
