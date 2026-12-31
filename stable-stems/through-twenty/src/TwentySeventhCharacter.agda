{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module TwentySeventhCharacter where

-- The corrected short axis is a genuine class. It is determined
-- by W₆ and the chart on S¹¹ and works for every James extension.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms

private module ComplementaryBit where
  -- For a group written as L × C₂, a homomorphism monic on L
  -- can kill at most one nonzero class. A nontrivial image lying
  -- in its kernel specifies that class, even before we choose
  -- a generator of the source.
  import Cubical.Foundations.HLevels
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Nat using (snotz)
  open import Cubical.Data.Sigma using (Σ≡Prop; ≡-×; _×_)
  open import Cubical.Data.Fin.Base using (fzero; fone)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Empty as Empty
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.MorphismProperties
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open IsGroupHom

  Bit = ℤGroup/ 2
  private
    module B = GroupStr (snd Bit)
    abstract
      one : (b : fst Bit) → ¬ (b ≡ fzero) → b ≡ fone
      one = ℤ/2-elim {A = λ i → ¬ (i ≡ fzero) → i ≡ fone}
        (λ h → Empty.rec (h refl)) (λ _ → refl)

  module At {L X Y : Group₀} (e : GroupEquiv (DirProd L Bit) X) (w : GroupHom X Y)
      (test : (i : fst L) → isInKer w (fst (fst e) (i , fzero)) → i ≡ GroupStr.1g (snd L)) where
    private
      module A = GroupStr (snd X)
      module V = GroupStr (snd Y)
      read : GroupHom (DirProd L Bit) Bit
      read = snd , makeIsGroupHom (λ _ _ → refl)
    bit = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e)) read

    abstract
      detect : (x : fst X) → isInKer w x → isInKer bit x → x ≡ A.1g
      detect x p q =
        let i = fst (invEq (fst e) x)
            t = cong (fst (fst e)) (≡-× (refl {x = i}) (sym q)) ∙ secEq (fst e) x
        in sym t ∙ cong (λ j → fst (fst e) (j , fzero)) (test i (cong (fst w) t ∙ p)) ∙ pres1 (snd e)

      agrees : (x y : fst X) → isInKer w x → isInKer w y → fst bit x ≡ fst bit y → x ≡ y
      agrees x y p q t = GroupTheory.·CancelR X (A.inv y)
        (detect (x A.· A.inv y)
          (pres· (snd w) x (A.inv y) ∙ cong₂ V._·_ p (presinv (snd w) y ∙ cong V.inv q)
            ∙ V.·InvR _)
          (pres· (snd bit) x (A.inv y) ∙ cong₂ B._·_ t (presinv (snd bit) y) ∙ B.·InvR _)
         ∙ sym (A.·InvR y))

      live : (x : fst X) → isInKer w x → ¬ (x ≡ A.1g) → fst bit x ≡ fone
      live x p n = one (fst bit x) (λ q → n (detect x p q))

    Mark = Σ[ x ∈ fst X ] isInKer w x × (fst bit x ≡ fone)

    module From {G : Group₀} (H : GroupHom G X) (zero : (x : fst G) → isInKer w (fst H x))
      (distinct : T.∥ Σ[ x ∈ fst G ] Σ[ y ∈ fst G ] ¬ (fst H x ≡ fst H y) ∥₁) where
      private module U = GroupStr (snd G)
      character = compGroupHom H bit

      abstract
        onto : isSurjective character
        onto = ℤ/2-elim {A = isInIm character}
          T.∣ GroupStr.1g (snd G) , pres1 (snd character) ∣₁
          (T.map (λ { (x , y , n) → x U.· U.inv y ,
            live _ (zero (x U.· U.inv y)) (λ t → n (GroupTheory.·CancelR X (A.inv (fst H y))
              (cong (fst H x A.·_) (sym (presinv (snd H) y)) ∙ sym (pres· (snd H) x _)
                ∙ t ∙ sym (A.·InvR _)))) }) distinct)

        mark : Mark
        mark = T.rec (λ u v → Σ≡Prop (λ _ → Cubical.Foundations.HLevels.isProp× (V.is-set _ _) (B.is-set _ _))
          (agrees (fst u) (fst v) (fst (snd u)) (fst (snd v)) (snd (snd u) ∙ sym (snd (snd v)))))
          (λ { (x , t) → fst H x , zero x , t }) (onto fone)

private module TwentySeventhReading where
  -- The fibre comparison at dimension 25 is faithful on 2-primary
  -- classes. Hence desuspending a James invariant twice gives an
  -- element killed by W₆, without a sign convention for the boundary.

  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import StemSeven.EtaPre as Pre

  private module HopfKernelNaturality where
    -- A triple suspension in the image of a Hopf homomorphism
    -- annihilates the corresponding fibre kernel after one suspension.
    -- This form needs only naturality of the geometric connecting map.
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Foundations.GroupoidLaws using (rUnit)
    open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
    open import Cubical.Data.Sigma using (ΣPathP)
    open import Cubical.HITs.Susp using (north; south; merid; Susp∙)
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; botᵣIso)
    open import Cubical.Homotopy.Group.LES using (module π'LES)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; trivGroupHom)
    open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
    open import LoopHopf using (module Between)
    import JamesInvariant
    import IntegralLine
    open ST using (∣_∣₂)

    private
      module Pull {Y : Pointed₀} {m n : ℕ} (u : S₊∙ (suc m) →∙ S₊∙ (suc n)) where
        Z = Susp∙ (typ Y)
        A = ST.setTruncIso (botᵣIso {A = Y} (suc n))
        B = ST.setTruncIso (botᵣIso {A = Y} (suc m))
        abstract
          up : (x : π' (suc n) (Ω Z)) →
            ST.map (_∘∙ suspMap m u) (Iso.fun A x) ≡ Iso.fun B (ST.map (_∘∙ u) x)
          up = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ∣_∣₂
            (cong (Iso.fun (botᵣIso {A = Y} (suc n)) f ∘∙_) (sym (Pre.With.to-normal u))
              ∙ ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , sym (rUnit refl)))

          down : (x : π' (2 + n) Z) →
            Iso.inv B (ST.map (_∘∙ suspMap m u) x) ≡ ST.map (_∘∙ u) (Iso.inv A x)
          down x = cong (Iso.inv B) (cong (ST.map (_∘∙ suspMap m u))
            (sym (Iso.sec A x)) ∙ up (Iso.inv A x)) ∙ Iso.ret B _

    module At (X : Pointed₀) (n : ℕ) where
      Y = S₊∙ (3 + n)
      Z = S₊∙ (4 + n)
      module L = Between X Y
      module From (h : L.James) (degree : GroupEquiv ℤGroup (π'Gr (3 + n) Z))
          (one : fst (fst degree) (pos 1) ≡ ∣ idfun∙ Z ∣₂) where
        module F = π'LES h
        module B = JamesInvariant.Loop.On h

        module Over {m : ℕ} (g : S₊∙ (suc m) →∙ S₊∙ (suc n)) where
          a = suspMap m g
          b = suspMap (suc m) a
          c = suspMap (2 + m) b
          private
            module D = B.At (suc m)
            module E = B.At (suc n)
            post = Pre.With.At.by g F.fib
            q = compGroupHom (Pre.With.At.by b Z) (compGroupHom (L.Target.down (2 + m)) D.δ)

            abstract
              value : isInIm (L.H h (2 + m)) ∣ c ∣₂ → isInKer q (fst (fst degree) (pos 1))
              value p = T.rec (ST.squash₂ _ _) (λ { (v , t) →
                cong (fst D.δ) (cong (fst (L.Target.down (2 + m)))
                  (cong (fst (Pre.With.At.by b Z)) one ∙ cong ∣_∣₂ (∘∙-idʳ c) ∙ sym t)
                  ∙ Iso.ret (fst (L.Target.adj (2 + m))) _)
                ∙ D.killed (fst (L.Source.down (2 + m)) v) }) p

              natural : (y : π' (3 + n) (Ω Z)) →
                fst q (fst (L.Target.up (2 + n)) y) ≡ fst post (fst E.δ y)
              natural y = cong (fst D.δ)
                (Pull.down {Y = Y} b (fst (L.Target.up (2 + n)) y)
                  ∙ cong (ST.map (_∘∙ b)) (Iso.ret (fst (L.Target.adj (2 + n))) y))
                ∙ B.natural g y

          abstract
            killed : isInIm (L.H h (2 + m)) ∣ c ∣₂ →
              (x : π' (2 + n) F.fib) → isInKer (F.fib→A (suc n)) x → isInKer post x
            killed p x r = T.rec (ST.squash₂ _ _) (λ { (y , t) →
              cong (fst post) (sym t) ∙ sym (natural y)
              ∙ IntegralLine.agree degree q trivGroupHom (value p) (fst (L.Target.up (2 + n)) y) })
              (E.exact-next x r)

  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv)
  open import Cubical.Algebra.Group.ZAction using (rUnitℤ·)
  open import HopfStable.PositiveHopf using (degree-basis; degree-basis-at-one)
  open import SevenRestriction using (encode; u)
  open import TwentySeventhTransfer using (module L; A₇)
  open import NineteenSixBound using (module Cup; module On; attach)
  open import NineteenSixExact using (A₆; Y; finite; sixteen)
  open import FourteenthDescent using (ten)
  open import FourteenTwelfthSplit using (A₁₀; E₁₀)
  open import FourteenUpperComplete using (passage)
  open import SixthBoundaryTrace using (module W)
  open import ThreeByThree using (send)
  import SixteenSixDouble

  open S using (∣_∣₂)
  open IsGroupHom

  module At (h : Cup.James) (p : Cup.Agreement encode u h) where
    H = L.H h 25
    read = compGroupHom H (GroupEquiv→GroupHom (invGroupEquiv passage))

    private
      module J = On h p
      module F = J.J₆
      module Low = L.With h J.J.D.j (λ _ → refl) 10
      module T₀ = HopfKernelNaturality.At.From (S₊∙ 6) 9 h (degree-basis 12) (degree-basis-at-one 12)

      abstract
        dies : isInKer Low.project (fst Low.include W.square)
        dies = Low.lower W.square ∙ cong (fst (L.Source.down 10)) (SixteenSixDouble.Section.zero W.w)
          ∙ pres1 (snd (L.Source.down 10))

        suspended : (x : fst A₇) (v : fst A₁₀) →
          fst (fst passage) (fst E₁₀ v) ≡ fst H x → isInKer F.i (fst attach (fst E₁₀ v))
        suspended x = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → S.squash₂ _ _))
          λ g e → Pre.With.commute g J.J.D.j W.square ∙
            T₀.Over.killed g T.∣ x , sym e ∣₁ (fst Low.include W.square) dies

        off : (x : fst A₇) (v : fst Y) → fst (fst passage) v ≡ fst H x → isInKer F.i (fst attach v)
        off x v e = T.rec (S.squash₂ _ _) (λ { (w , t) →
          cong (fst F.i) (cong (fst attach) (sym t)) ∙ suspended x w (cong (fst (fst passage)) t ∙ e) }) (ten v)

    abstract
      killed : (x : fst A₇) → isInKer attach (fst read x)
      killed x = cong fst (F.Count.monic finite 4
        {x = fst attach (fst read x) , send {n = 16} attach _ (sixteen (fst read x))}
        {y = _ , rUnitℤ· A₆ (pos 16)} (off x _ (secEq (fst passage) (fst H x)) ∙ sym (pres1 (snd F.i))))

open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Fin.Base using (fone; fzero; fzero≠fone)
open import Cubical.Data.Sigma using (Σ≡Prop; _×_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as S
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import NineteenSixExact using (A₆)
open import ThreeByThree using (send; Period)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import SevenRestriction using (encode; u; one; letter)
open import FourteenUpperComplete using (passage)
open import NineteenSixBound using (module Cup; attach)
open import NineteenSquareLine using (A₁₁; twenty-five-eleven)
open import NineteenFifthMono using (mono)
open import NineteenFourthLower using (five)
open import NineteenMiddleBinary using (module S₇)
open import TwentySeventhTransfer using (A₇; c₇; Y)
import NineteenLowUpper
import NineteenSixSaturation
import TwentySeventhCut

import TwentySevenIntegral

import CyclicParityKernel
open IsGroupHom

private
  module Upper = NineteenLowUpper.From S₇.chart S₇.period
  module M = ComplementaryBit.At twenty-five-eleven attach
    (NineteenSixSaturation.monic mono five Upper.seven)
  module X = GroupStr (snd A₇)
  module Scale = Torsion A₇ c₇ 12

module Over (h : Cup.James) (p : Cup.Agreement encode u h) where
  open TwentySeventhReading.At h p public
  private
    abstract
      distinct : T.∥ Σ[ x ∈ fst A₇ ] Σ[ y ∈ fst A₇ ] ¬ (fst read x ≡ fst read y) ∥₁
      distinct = T.rec T.squash₁ (λ { (v , t) → T.rec T.squash₁ (λ { (x , q , _) →
        T.map (λ { (y , r , _) → x , y , λ l → fzero≠fone {k = 0}
          (snd v (sym q ∙ sym (secEq (fst passage) _) ∙ cong (fst (fst passage)) l
            ∙ secEq (fst passage) _ ∙ r)) }) (t fone) }) (t fzero) }) (TwentySeventhCut.At.family h p)
  module D = M.From read killed distinct

  abstract
    detects : (x : fst A₇) → ¬ Period 12 A₇ x → fst D.character x ≡ fone
    detects x n = M.live _ (killed x) (λ t → n (T.rec (X.is-set _ _)
      (λ e → CyclicParityKernel.At.kill 23 e D.character D.onto Scale.scale
        (λ v → sym (multiply A₇ v 2 12) ∙ Chart.period 23 _ e v)
        x (cong (fst M.bit) t ∙ pres1 (snd M.bit))) TwentySevenIntegral.twenty-seven-seven))

private
  abstract
    selected : M.Mark
    selected = T.rec (λ v w → Σ≡Prop (λ _ → isProp× (S.squash₂ _ _) (GroupStr.is-set (snd ComplementaryBit.Bit) _ _))
        (M.agrees (fst v) (fst w) (fst (snd v)) (fst (snd w)) (snd (snd v) ∙ sym (snd (snd w)))))
      (λ { (h , p) → Over.D.mark h p }) (Cup.extension encode one u letter)

entry : fst A₁₁
entry = fst selected

axis : fst Y
axis = fst (fst passage) entry

zero : isInKer attach entry
zero = fst (snd selected)

bit : fst M.bit entry ≡ fone
bit = snd (snd selected)

abstract
  two : Period 2 A₁₁ entry
  two = M.detect (pos 2 ℤ[ A₁₁ ]· entry) (homPresℤ· attach entry (pos 2)
    ∙ cong (pos 2 ℤ[ A₆ ]·_) zero ∙ rUnitℤ· A₆ (pos 2))
    (homPresℤ· M.bit entry (pos 2) ∙ cong (pos 2 ℤ[ ComplementaryBit.Bit ]·_) bit)

  on-generator : (h : Cup.James) (p : Cup.Agreement encode u h) (x : fst A₇) →
    ¬ Period 12 A₇ x → fst (Over.H h p) x ≡ axis
  on-generator h p x n = sym (secEq (fst passage) _) ∙ cong (fst (fst passage))
    (M.agrees _ _ (Over.killed h p x) zero (Over.detects h p x n ∙ sym bit))
