{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdConeKernel where

-- For t : S¹¹ → J₂(S⁴), the fibre of J₂ → C(t) has a copy of
-- S¹¹. The quotient has suspended bottom sphere S¹⁵, so π₁₅ of
-- the fibre has period two. This includes the mixed Whitehead term.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; compIso)
open import Cubical.Data.Nat using (ℕ; suc; zero)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Susp using (Susp; Susp∙; Susp^'; toSuspPointed; north; congSuspIso; congSuspEquiv)
open import Cubical.HITs.SmashProduct using (_⋀_; SuspSmashCommIso)
open import Cubical.HITs.Wedge using (fold⋁)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω→)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Vanishing using (fourth-stem)
open import StableStems.ClassicalLow using (first)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.NineRunExcision using (up; c-up; cf-up; move-exp)
open import StemSeven.CircleExponents using (Exponent)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import SuspendedClasses using (step)
open import StemSeven.JamesBoundary using (third-attaching)
import StemSeven.JamesReading as J
import SmashTwoSuspensions as Shift
import RimQuotient
import FibreConeExcision as Excision

module R = RimQuotient.For (S₊∙ 11) (fst third-attaching)
into : typ J.stage → typ R.C
into = P.inr
incl : J.stage →∙ R.C
incl = into , sym (cong into (snd third-attaching)) ∙ sym (P.push (ptSn 11))
module L = π'LES incl
Q = P.cofib∙ R.gap
G = π'Gr 14 L.fib
i = π'∘∙Hom 14 incl

private
  open IsGroupHom
  shift : (n : ℕ) → Iso (S₊∙ (suc (suc n)) ⋀ R.W) (Susp (Susp (Susp^' n (typ R.W))))
  shift zero = Shift.For.two R.W
  shift (suc n) = compIso (SuspSmashCommIso {A = S₊∙ (suc (suc n))} {B = R.W})
    (congSuspIso (shift n))

  bottom : S₊∙ 4 →∙ R.C
  bottom = incl ∘∙ (P.inr , refl)

  abstract
    connected : isConnectedFun 12 (fst incl)
    connected = inrConnected 12 (λ _ → tt) (fst third-attaching)
      (isConnected→isConnectedFun 12 (sphereConnected 11))

    low : isConnectedFun 8 (fst bottom)
    low = isConnectedComp _ _ 8 (isConnectedFunSubtr 8 4 _ connected)
      (inrConnected 8 (λ _ → tt) (fold⋁ ∘ J.J₂.W) (isConnected→isConnectedFun 8
        (isConnectedRetractFromIso 8 (IsoSphereJoin 3 3) (sphereConnected 7))))

    loops : isConnected 4 (typ R.W)
    loops = isConnectedPath 4 (isConnectedFun→isConnected 5
      (isConnectedFunCancel (fst bottom) (λ _ → tt) 4 (isConnectedFunSubtr 4 4 _ low)
        (isConnected→isConnectedFun 5 (sphereConnected 4)))) _ _

    gap : isConnectedFun 10 R.gap
    gap = isConnectedFunCancel' R.gap (λ _ → tt) 10
      (isConnected→isConnectedFun 11 (isConnectedSubtr 11 1 (connected (pt R.C))))
      (isConnected→isConnectedFun 10 (isConnectedSubtr 10 2 (sphereConnected 11)))

    quotient : Susp (typ Q) ≃ Susp^' 12 (typ R.W)
    quotient = compEquiv R.quotient (congSuspEquiv (isoToEquiv (shift 9)))

  Y = Susp∙ (Susp^' 11 (typ R.W))
  d = fst (Ω→ bottom) ∘ fst (toSuspPointed (S₊∙ 3))
  pushed : S₊∙ 15 →∙ Y
  pushed = up 12 d , refl
  r = π'∘∙Hom 15 pushed
  e = step Q 9 14 (isConnectedCofib 9 {f = R.gap} gap) (3 , refl)
  h = GroupEquiv→GroupHom e

  abstract
    onto : isConnectedFun 17 (fst pushed)
    onto = cf-up 12 5 d (isConnectedComp _ _ 5
      (isConnectedFunSubtr 5 2 _ (isConnectedΩ→ 7 bottom low))
      (isConnectedFunSubtr 5 1 _ (isConnectedσ 2 {A = S₊∙ 3} (sphereConnected 3))))

    cover : Exponent 2 (π'Gr 15 Y)
    cover x = T.rec (ST.squash₂ _ _) (λ { (v , t) →
      cong (pos 2 ℤ[ π'Gr 15 Y ]·_) (sym t)
      ∙ sym (homPresℤ· r v (pos 2)) ∙ cong (fst r)
        (Chart.period 1 _ (first 12) v) ∙ pres1 (snd r) })
      (post-surjective 15 pushed onto x)

    one : Exponent 2 (π'Gr 15 (Susp∙ (typ Q)))
    one = move-exp 15 2 quotient (isConnectedSubtr 2 14 (c-up 12 4 loops)) north cover north

    bound : Exponent 2 (π'Gr 14 Q)
    bound x = sym (retEq (fst e) _)
      ∙ cong (invEq (fst e)) (homPresℤ· h x (pos 2) ∙ one _ ∙ sym (pres1 (snd h)))
      ∙ retEq (fst e) _

  module At (p : R.gap (ptSn 11) ≡ pt L.fib) where
    u : S₊∙ 11 →∙ L.fib
    u = R.gap , p
    module A = Excision.Attachment 14 11 5 refl (sphereConnected 11) u
      (isConnectedFunSubtr 6 4 _ gap)
    f = π'∘∙Hom 14 A.j
    g = π'∘∙Hom 14 u
    abstract
      two : Exponent 2 G
      two x = T.rec (ST.squash₂ _ _) (λ { (z , a) → sym a
        ∙ cong (fst g) (isContr→isProp (fourth-stem 5) z (1π' 15)) ∙ pres1 (snd g) })
        (A.kernel _ (homPresℤ· f x (pos 2) ∙ bound _))

abstract
  two : Exponent 2 G
  two x = Tr.rec (ST.squash₂ _ _) (λ p → At.two p x)
    (fst (isConnectedPath 1 (isConnectedSubtr 2 10 (connected (pt R.C))) (R.gap (ptSn 11)) (pt L.fib)))

  kernel : (x : fst (π'Gr 14 J.stage)) → isInKer i x →
    pos 2 ℤ[ π'Gr 14 J.stage ]· x ≡ 1π' 15
  kernel x z = T.rec (ST.squash₂ _ _) (λ { (v , q) → cong (pos 2 ℤ[ π'Gr 14 J.stage ]·_) (sym q)
    ∙ sym (homPresℤ· (L.fib→A 14) v (pos 2))
    ∙ cong (fst (L.fib→A 14)) (two v) ∙ pres1 (snd (L.fib→A 14)) })
    (L.Ker-A→B⊂Im-fib→A 14 x z)
