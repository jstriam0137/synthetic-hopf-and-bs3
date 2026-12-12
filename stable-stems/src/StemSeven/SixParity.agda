{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.SixParity where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group.Morphisms

private
  module RankOneKernel where
    -- Two integer coordinates on a group have the same kernel if one
    -- factors through the other and takes a nonzero value.
    open import Cubical.Data.Int using (ℤ; pos; ·rCancel; ·Comm)
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; rUnitℤ·)

    module On (A : Group₀) (p h : GroupHom A ℤGroup)
      (kernel : (x : fst A) → isInKer p x → isInKer h x)
      (w : fst A) (nz : ¬ isInKer h w) where

      private
        module G = GroupStr (snd A)
        module Z = GroupStr (snd ℤGroup)
        open IsGroupHom

        same : (u v : fst A) → fst p u ≡ fst p v → fst h u ≡ fst h v
        same u v e = GroupTheory.·CancelR ℤGroup (Z.inv (fst h v))
          (sym (pres· (snd h) u _ ∙ cong (fst h u Z.·_) (presinv (snd h) v))
            ∙ kernel (u G.· G.inv v)
              (pres· (snd p) u _ ∙ cong₂ Z._·_ e (presinv (snd p) v) ∙ Z.·InvR _)
            ∙ sym (Z.·InvR _))

      abstract
        reflect : (x : fst A) → isInKer h x → isInKer p x
        reflect x z = ·rCancel (fst h w) (fst p x) (pos 0)
          (ℤ·≡· (fst p x) (fst h w) ∙ sym (homPresℤ· h w (fst p x))
            ∙ same (fst p x ℤ[ A ]· w) (fst p w ℤ[ A ]· x)
              (homPresℤ· p w (fst p x) ∙ sym (ℤ·≡· (fst p x) (fst p w))
               ∙ ·Comm (fst p x) (fst p w) ∙ ℤ·≡· (fst p w) (fst p x)
               ∙ sym (homPresℤ· p x (fst p w)))
            ∙ homPresℤ· h x (fst p w) ∙ cong (fst p w ℤ[ ℤGroup ]·_) z
            ∙ rUnitℤ· ℤGroup (fst p w) ∙ sym (ℤ·≡· (pos 0) (fst h w)))
          nz

private
  module SixHopfKernel where
    -- The integer rim coordinate of J₂(S⁵) and the Hopf invariant
    -- have the same kernel in π₁₁(S⁶). Thus exactly the classes with
    -- zero Hopf invariant desuspend by one dimension.
    open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
    open import Cubical.Data.Int using (pos; abs; isSetℤ)
    open import Cubical.Data.Nat using (snotz)
    open import Cubical.HITs.Sn using (S₊∙)
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Connected using (isConnectedFunSubtr)
    open import Cubical.Homotopy.Group.Base
    open import Cubical.Algebra.Group.MorphismProperties
    open import HopfKernel.AttachmentKernel using (post-injective; post-surjective)
    open import HopfStable.PositiveHopf using (degree-basis)
    open import StemSeven.SixRimInjection using (H; x; absolute)
    open import StemSeven.SixSuspensionZero using (first; first-invariant)

    import StemSeven.JamesStage as J

    A = π'Gr 10 (S₊∙ 6)
    private
      module M = J.At 3
      module R = M.InDegree 9
      F = π'Gr 8 M.Q.fib
      bij : BijectionIso (π'Gr 8 (S₊∙ 9)) F
      BijectionIso.fun bij = π'∘∙Hom 8 M.rim
      BijectionIso.inj bij = post-injective 8 M.rim (isConnectedFunSubtr 11 2 _ M.rim-connected)
      BijectionIso.surj bij = post-surjective 8 M.rim (isConnectedFunSubtr 10 3 _ M.rim-connected)
      basis = compGroupEquiv (degree-basis 8) (BijectionIsoToGroupEquiv bij)
      e = R.equiv (3 , refl)
      back = GroupEquiv→GroupHom (invGroupEquiv e)
      p = M.Q.B→fib 8
      d = GroupEquiv→GroupHom (invGroupEquiv basis)
      coord = compGroupHom (compGroupHom back p) d
      open IsGroupHom

      abstract
        exact : (a : fst A) → isInKer coord a → isInIm first a
        exact a z = T.map (λ { (b , r) → b , sym (R.realize-bottom b)
          ∙ cong (fst R.realize) r ∙ secEq (fst e) a })
          (M.Q.Ker-B→fib⊂Im-A→B 8 (fst back a)
            (sym (secEq (fst basis) _) ∙ cong (fst (fst basis)) (z ∙ sym (pres1 (snd d))) ∙ secEq (fst basis) _))

        kernel : (a : fst A) → isInKer coord a → isInKer H a
        kernel a z = T.rec (isSetℤ _ _) (λ { (b , r) →
          cong (fst H) (sym r) ∙ first-invariant b }) (exact a z)

      module Test = RankOneKernel.On A coord H kernel x (λ z → snotz (sym absolute ∙ cong abs z))

    abstract
      lift-zero : (a : fst A) → isInKer H a → isInIm first a
      lift-zero a z = exact a (Test.reflect a z)

-- Hopf invariant one in dimension six is the exact obstruction to
-- the spanning hypothesis. All orientation choices cancel modulo two.
open import Cubical.Data.Int using (ℤ; pos; -_; abs→⊎)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; rUnitℤ·)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import StemThree.CyclicCoordinateBound using (modulo; modulo-zero-multiple)
open import StemSeven.LowerRims using (module D)
open import StemSeven.SquareTests using (Six; Spans; E₅)
open SixHopfKernel using (A; lift-zero)
open import StemSeven.SixRimInjection using (H; x; G; gen; absolute; column-injective)
open import StemSeven.SixSuspensionZero using (first-invariant)

NoOne = (a : fst A) → ¬ fst H a ≡ pos 1
modH = compGroupHom H (modulo 1)
Even = (a : fst A) → isInKer modH a

private
  module U = GroupStr (snd A)
  module V = GroupStr (snd G)
  module Z = GroupStr (snd ℤGroup)
  module F = GroupStr (snd (ℤGroup/ 2))
  open IsGroupHom

  abstract
    oriented : Σ[ u ∈ fst G ] fst H (fst D.column u) ≡ pos 2
    oriented = choose (abs→⊎ _ 2 absolute)
      where
      choose : (fst H x ≡ pos 2) ⊎ (fst H x ≡ - pos 2) →
        Σ[ u ∈ fst G ] fst H (fst D.column u) ≡ pos 2
      choose (inl p) = gen , p
      choose (inr p) = V.inv gen , presinv (snd (compGroupHom D.column H)) gen ∙ cong -_ p

    fit : (z : ℤ) → isInKer (modulo 1) z →
      Σ[ u ∈ fst G ] fst H (fst D.column u) ≡ z
    fit z p = let t = modulo-zero-multiple 1 z p in
      (fst t ℤ[ G ]· fst oriented) , homPresℤ· (compGroupHom D.column H) (fst oriented) (fst t)
      ∙ cong (fst t ℤ[ ℤGroup ]·_) (snd oriented) ∙ sym (ℤ·≡· (fst t) (pos 2)) ∙ snd t

    impossible : NoOne → (a : fst A) → fst modH a ≡ fone → Empty.⊥
    impossible none a p = none (U.inv (fst D.column (fst z)) U.· a)
      (pres· (snd H) _ a ∙ cong (Z._· fst H a)
        (presinv (snd H) _ ∙ cong Z.inv (snd z)) ∙ cong (Z.inv d Z.·_)
          (sym (sym (Z.·Assoc (fst H a) (Z.inv (pos 1)) (pos 1))
          ∙ cong (fst H a Z.·_) (Z.·InvL (pos 1)) ∙ Z.·IdR _))
        ∙ Z.·Assoc (Z.inv d) d (pos 1) ∙ cong (Z._· pos 1) (Z.·InvL d) ∙ Z.·IdL (pos 1))
      where
      d : ℤ
      d = fst H a Z.· Z.inv (pos 1)
      z : Σ[ u ∈ fst G ] fst H (fst D.column u) ≡ d
      z = fit d (pres· (snd (modulo 1)) _ _ ∙ cong₂ F._·_ p (presinv (snd (modulo 1)) (pos 1)) ∙ F.·InvR fone)

    zero : (u : fst G) → isInKer modH (fst D.column u)
    zero u = let k , eq = πₙ'Sⁿ-gen-by-idfun 10 u in
      cong (fst (compGroupHom D.column modH)) eq
      ∙ homPresℤ· (compGroupHom D.column modH) gen k
      ∙ cong (k ℤ[ ℤGroup/ 2 ]·_) base ∙ rUnitℤ· (ℤGroup/ 2) k
      where
      choose : (fst H x ≡ pos 2) ⊎ (fst H x ≡ - pos 2) → fst modH x ≡ fzero
      choose (inl p) = cong (fst (modulo 1)) p
      choose (inr p) = cong (fst (modulo 1)) p
      base : fst modH x ≡ fzero
      base = choose (abs→⊎ _ 2 absolute)

abstract
  even : NoOne → Even
  even n a = ℤ/2-elim {A = λ i → fst modH a ≡ i → fst modH a ≡ fzero}
    (λ p → p) (λ p → Empty.rec (impossible n a p)) (fst modH a) refl

  spans : Even → Spans
  spans h a = T.map (λ { (b , p) → u , b , cong (v U.·_) p
      ∙ U.·Assoc v (U.inv v) a ∙ cong (U._· a) (U.·InvR v) ∙ U.·IdL a })
    (lift-zero (U.inv v U.· a) (pres· (snd H) _ a ∙ cong (Z._· fst H a)
      (presinv (snd H) v ∙ cong Z.inv (snd z)) ∙ Z.·InvL _))
    where
    z : Σ[ u ∈ fst G ] fst H (fst D.column u) ≡ fst H a
    z = fit (fst H a) (h a)
    u : fst G
    u = fst z
    v : fst A
    v = fst D.column u

  necessary : Spans → Even
  necessary s a = T.rec (F.is-set _ _) (λ { (u , v , p) → cong (fst modH) (sym p)
    ∙ pres· (snd modH) _ _ ∙ cong₂ F._·_ (zero u) (cong (fst (modulo 1)) (first-invariant v))
    ∙ F.·IdL _ }) (s a)

  six : NoOne → Six
  six n = column-injective , spans (even n)

  no-one : Six → NoOne
  no-one s a p = snotz (cong fst (sym (cong (fst (modulo 1)) p) ∙ necessary (snd s) a))
